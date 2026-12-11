#!/usr/bin/env python3
"""Exact-diagonalization sanity checks for Theorem T3.1 (CM-06, long-range LSM).

Model (even ring, spin-1/2, sites 0..L-1):
    H_L = sum_{i<j} Jz(d) Sz_i Sz_j + Jp(d) K_ij,   K_ij = Sx_i Sx_j + Sy_i Sy_j,
    d = min(|i-j|, L-|i-j|),   |Jz(r)| + |Jp(r)| <= C r^{-alpha}.
Constants: J = C zeta(alpha), b_alpha = 2^{alpha-1} pi^2, G = b_alpha C / 2, v = 4 J.

Every inequality used in the proof of T3.1 is evaluated numerically and reported as a
ratio lhs/rhs (must be <= 1) or as an absolute residual (must vanish).  Numerics cannot
prove the size-uniform statements; they test signs, constants and the symmetry steps.

Modes:
    main    structured + random profiles, several alpha, L = 8..Lmax (sparse Lanczos)
    random  many random profiles at small L (dense), worst-case ratios
    filter  spectral-filter step of part (ii) at L <= 12 (dense sectors)
    lr      Lieb-Robinson sum (3.5) on the full Hilbert space at L = 8 (and 10)
    bf      Fourier criterion of part (iv) for monotone one-sign tails (no ED)
"""
import argparse
import json
import math
import sys
import time
from itertools import combinations

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sla
from scipy.integrate import quad
from scipy.special import erf, zeta

RMAX = 16          # profiles are defined for distances 1..RMAX (L <= 2*RMAX)
DENSE_MAX = 1500   # sectors up to this dimension are diagonalized densely
SLACK = 1e-9       # allowed relative slack in "<=" checks


# ---------------------------------------------------------------- profiles
class Profile:
    """Fixed real profiles Jz(r), Jp(r), r = 1..RMAX (index 0 unused)."""

    def __init__(self, name, alpha, C, jz, jp):
        self.name, self.alpha, self.C = name, float(alpha), float(C)
        self.jz = np.asarray(jz, float)
        self.jp = np.asarray(jp, float)
        env = C * np.arange(1, RMAX + 1, dtype=float) ** (-alpha)
        excess = np.abs(self.jz[1:]) + np.abs(self.jp[1:]) - env
        assert np.all(excess <= 1e-12 * env), f"envelope violated in {name}"

    def as_dict(self):
        return {"name": self.name, "alpha": self.alpha, "C": self.C,
                "Jz": self.jz[1:].tolist(), "Jp": self.jp[1:].tolist()}


def env(alpha, C=1.0):
    e = np.zeros(RMAX + 1)
    e[1:] = C * np.arange(1, RMAX + 1, dtype=float) ** (-alpha)
    return e


def structured_profiles(alpha, C=1.0):
    e = env(alpha, C)
    r = np.arange(RMAX + 1)
    alt = np.where(r % 2 == 1, 1.0, -1.0)          # + at odd r, - at even r
    out = []
    out.append(Profile("heis_af", alpha, C, e / 2, e / 2))
    out.append(Profile("xxz_af_D0.5", alpha, C, 0.5 * e / 1.5, e / 1.5))
    out.append(Profile("xy_ferro", alpha, C, 0 * e, -e))                       # gauge eta = 1
    out.append(Profile("xxz_ferroXY_afZ", alpha, C, 0.4 * e, -0.6 * e))        # gauge eta = 1
    out.append(Profile("unfrustrated_af", alpha, C, 0.3 * alt * e, 0.7 * alt * e))  # gauge (-1)^i
    out.append(Profile("ising_dominant", alpha, C, 0.9 * e, 0.1 * e))
    jz = e / 2
    jp = e / 2
    jz[1] = jp[1] = e[1] / 4                      # frustrated: weak AF J1, maximal AF J2 and tail
    out.append(Profile("j2_dominant_af", alpha, C, jz, jp))
    tail_sign = np.where(r >= 3, -1.0, 1.0)       # AF short range, ferro tail
    out.append(Profile("af_short_ferro_tail", alpha, C, 0.5 * e * tail_sign, 0.5 * e * tail_sign))
    return out


def random_profile(alpha, rng, C=1.0, af_bias=0.5, tag="rand"):
    e = env(alpha, C)
    rho = e * rng.uniform(0, 1, RMAX + 1) ** 0.5
    lam = rng.uniform(0, 1, RMAX + 1)
    sz = np.where(rng.uniform(size=RMAX + 1) < af_bias, 1.0, -1.0)
    sp_ = np.where(rng.uniform(size=RMAX + 1) < af_bias, 1.0, -1.0)
    jz = sz * lam * rho
    jp = sp_ * (1 - lam) * rho
    jz[0] = jp[0] = 0.0
    return Profile(tag, alpha, C, jz, jp)


# ---------------------------------------------------------------- ED helpers
def d_ring(L, r):
    r %= L
    return min(r, L - r)


def sector_states(L, nup):
    if nup < 0 or nup > L:
        return None
    n = math.comb(L, nup)
    st = np.fromiter((sum(1 << i for i in c) for c in combinations(range(L), nup)),
                     dtype=np.int64, count=n)
    st.sort()
    return st


def build_H(L, st, prof):
    n = len(st)
    bits = ((st[:, None] >> np.arange(L)) & 1).astype(np.int8)
    sz = bits - 0.5
    diag = np.zeros(n)
    rows, cols, vals = [], [], []
    for i in range(L):
        for j in range(i + 1, L):
            d = d_ring(L, j - i)
            jz, jp = prof.jz[d], prof.jp[d]
            if jz != 0.0:
                diag += jz * sz[:, i] * sz[:, j]
            if jp != 0.0:
                src = np.nonzero(bits[:, i] != bits[:, j])[0]
                if len(src):
                    tgt = np.searchsorted(st, st[src] ^ ((1 << i) | (1 << j)))
                    rows.append(tgt)
                    cols.append(src)
                    vals.append(np.full(len(src), jp / 2.0))
    H = sp.diags(diag).tocsr()
    if vals:
        H = H + sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))),
                              shape=(n, n))
    return H, sz


def lowest(H, k, seed=1):
    n = H.shape[0]
    k = min(k, n)
    if n <= DENSE_MAX:
        w, V = np.linalg.eigh(H.toarray())
        return w[:k], V[:, :k]
    rng = np.random.default_rng(seed)
    w, V = sla.eigsh(H, k=k, which="SA", tol=1e-13, v0=rng.standard_normal(n), maxiter=200000)
    o = np.argsort(w)
    return w[o], V[:, o]


def hnorm(jz, jp):
    """Operator norm of jz Sz Sz + jp K (eigenvalues jz/4, -jz/4 +- jp/2)."""
    return max(abs(jz / 4), abs(-jz / 4 + jp / 2), abs(-jz / 4 - jp / 2))


class Checks:
    def __init__(self):
        self.items = {}

    def le(self, name, lhs, rhs):
        """record lhs <= rhs as a ratio; also keep the raw numbers."""
        lhs, rhs = float(lhs), float(rhs)
        ok = lhs <= rhs + SLACK * max(1.0, abs(rhs))
        ratio = lhs / rhs if rhs > 0 else (0.0 if lhs <= 0 else math.inf)
        prev = self.items.get(name)
        if prev is None or ratio > prev["ratio"]:
            self.items[name] = {"type": "le", "lhs": lhs, "rhs": rhs, "ratio": ratio, "ok": ok
                                and (prev is None or prev["ok"])}
        elif not ok:
            self.items[name]["ok"] = False

    def nonpos(self, name, x, tol=1e-10):
        """record x <= 0 (sign statements); residual = max(0, x)."""
        resid = max(0.0, float(x))
        prev = self.items.get(name)
        if prev is None or resid > prev["resid"]:
            self.items[name] = {"type": "sign", "resid": resid, "ok": resid <= tol
                                and (prev is None or prev["ok"])}
        elif resid > tol:
            self.items[name]["ok"] = False

    def zero(self, name, resid, tol=1e-8):
        resid = float(abs(resid))
        prev = self.items.get(name)
        if prev is None or resid > prev["resid"]:
            self.items[name] = {"type": "zero", "resid": resid, "ok": resid <= tol}

    def all_ok(self):
        return all(v["ok"] for v in self.items.values())


# ---------------------------------------------------------------- one ED run
def ed_run(L, prof, want_filter=False, b_grid=None):
    assert L % 2 == 0 and L <= 2 * RMAX
    a, C = prof.alpha, prof.C
    M = L // 2
    J = C * zeta(a)
    b_al = 2 ** (a - 1) * math.pi ** 2
    G = b_al * C / 2
    v = 4 * J
    out = {"L": L, "profile": prof.name, "alpha": a}

    # --- spectrum in every magnetization sector m = nup - M >= 0 (m < 0 mirrors by Rx)
    sectors = {}
    for nup in range(M, L + 1):
        st = sector_states(L, nup)
        H, sz = build_H(L, st, prof)
        k = 3 if nup == M else (2 if nup == M + 1 else 1)
        w, V = lowest(H, k)
        sectors[nup - M] = {"st": st, "H": H, "sz": sz, "w": w, "V": V}
    e0 = sectors[0]["w"][0]
    e1 = sectors[0]["w"][1] if len(sectors[0]["w"]) > 1 else math.inf
    other = min(sectors[m]["w"][0] for m in sectors if m >= 1)
    E0 = min(e0, other)
    tol = 1e-8 * max(1.0, abs(E0))
    unique = (abs(e0 - E0) <= tol) and (e1 - e0 > tol) and (other - e0 > tol)
    out.update({"E0": E0, "unique": bool(unique)})
    if not unique:
        out["note"] = "degenerate ground space: T3.1 makes no claim at this size"
        return out
    delta = min(e1, other) - E0
    out["delta"] = delta

    st, H, sz = sectors[0]["st"], sectors[0]["H"], sectors[0]["sz"]
    psi = np.real_if_close(sectors[0]["V"][:, 0])
    psi = psi / np.linalg.norm(psi)
    bits = (sz + 0.5).astype(np.int8)
    ck = Checks()
    # Davis-Kahan: the computed ground vector is accurate to ~ ||H psi - E0 psi|| / delta.
    # Identities that hold for the exact eigenvector are tested with this tolerance, which
    # matters only at nearly degenerate sizes (delta ~ 1e-7, e.g. cat states).
    dk = float(np.linalg.norm(H @ psi - E0 * psi)) / delta
    vtol = 1e-8 + 10 * dk
    out["davis_kahan"] = dk

    # --- correlations k(r) = <K_{i,i+r}> = 2<Sx_i Sx_{i+r}>
    def K_exp(i, j):
        src = np.nonzero(bits[:, i] != bits[:, j])[0]
        tgt = np.searchsorted(st, st[src] ^ ((1 << i) | (1 << j)))
        return 0.5 * float(np.dot(psi[src], psi[tgt]))

    k = np.array([0.5] + [K_exp(0, r) for r in range(1, L)])
    k_site1 = np.array([0.5] + [K_exp(1, (1 + r) % L) for r in range(1, L)])
    ck.zero("translation invariance of k", np.max(np.abs(k - k_site1)), tol=vtol)
    ck.zero("k even: k(r)=k(L-r)", np.max(np.abs(k[1:] - k[1:][::-1])), tol=vtol)
    s = np.fft.fft(k)
    ck.zero("s_n real", np.max(np.abs(s.imag)), tol=vtol)
    s = s.real
    ck.nonpos("s_n >= 0", -s.min())
    ck.zero("mean of s_n = 1/2", s.mean() - 0.5)

    # --- interaction norms
    Jstar = sum(hnorm(prof.jz[d_ring(L, j)], prof.jp[d_ring(L, j)]) for j in range(1, L))
    ck.le("J* <= J = C zeta(alpha)", Jstar, J)

    # --- (3.3) twist: orthogonality, exact cost, formula, bound
    q1 = 2 * math.pi / L
    phase = q1 * (sz @ np.arange(1, L + 1))
    up = np.exp(1j * phase) * psi
    um = np.exp(-1j * phase) * psi
    ck.zero("<psi|U psi> = 0 (momentum shift by pi)", abs(np.vdot(psi, up)), tol=vtol)
    ck.zero("<psi|U^-1 psi> = 0", abs(np.vdot(psi, um)), tol=vtol)
    eps_p = np.vdot(up, H @ up).real - E0
    eps_m = np.vdot(um, H @ um).real - E0
    eps_lin = 0.5 * (eps_p + eps_m)
    r = np.arange(L)
    a_r = np.array([0.0] + [prof.jp[d_ring(L, rr)] * (1 - math.cos(q1 * rr)) for rr in range(1, L)])
    eps_formula = -(L / 2) * float(np.dot(a_r, k))
    ck.zero("eps_lin direct = -(L/2) sum a_r k(r)", eps_lin - eps_formula, tol=1e-8 * max(1, abs(eps_lin)))
    ck.le("(3.3) delta <= eps_lin (twist +)", delta, eps_p)
    ck.le("(3.3) delta <= eps_lin (twist -)", delta, eps_m)
    ck.le("(3.3) delta <= eps_lin", delta, eps_lin)
    sum_abs_k = float(np.sum(np.abs(k[1:])))
    ck.le("(3.3) eps_lin <= G L^{1-a} sum_{r!=0}|k|", eps_lin, G * L ** (1 - a) * sum_abs_k)
    chi_bound = max(abs(prof.jp[d_ring(L, rr)]) * (1 - math.cos(q1 * rr)) for rr in range(1, L))
    ck.le("|Jp(d)| chi_r <= C b_alpha L^{-alpha}", chi_bound, C * b_al * L ** (-a))

    # --- (3.2)/(3.4) plane waves: weights, double commutators, caps
    stp, Hp = sectors[1]["st"], sectors[1]["H"]
    stm = sector_states(L, M - 1)
    Hm, _ = build_H(L, stm, prof)

    def apply_A(c):
        vp = np.zeros(len(stp), complex)
        vm = np.zeros(len(stm), complex)
        for j in range(L):
            dn = np.nonzero(bits[:, j] == 0)[0]
            vp[np.searchsorted(stp, st[dn] | (1 << j))] += 0.5 * c[j] * psi[dn]
            upi = np.nonzero(bits[:, j] == 1)[0]
            vm[np.searchsorted(stm, st[upi] & ~(1 << j))] += 0.5 * c[j] * psi[upi]
        return vp / math.sqrt(L), vm / math.sqrt(L)

    def excess(vp, vm):
        return (np.vdot(vp, Hp @ vp).real - E0 * np.vdot(vp, vp).real
                + np.vdot(vm, Hm @ vm).real - E0 * np.vdot(vm, vm).real)

    jj = np.arange(L)
    filt_data = []
    for n in range(L):
        qn = 2 * math.pi * n / L
        Avp, Avm = apply_A(np.exp(-1j * qn * jj))
        Bvp, Bvm = apply_A(np.exp(1j * qn * jj))
        nA = np.vdot(Avp, Avp).real + np.vdot(Avm, Avm).real
        nB = np.vdot(Bvp, Bvp).real + np.vdot(Bvm, Bvm).real
        ck.zero("2<A_q^+ A_q> = s_n", 2 * nA - s[n])
        ck.zero("[A,A^+]=0: <A^+A> = <AA^+>", nA - nB)
        dc = excess(Avp, Avm) + excess(Bvp, Bvm)
        ck.le("(3.2) delta(|A psi|^2+|A^+ psi|^2) <= <[A^+,[H,A]]>", delta * (nA + nB), dc)
        ck.le("(3.2) <[A^+,[H,A]]> <= (4/L) sum||h|| = 2J*", dc, 2 * Jstar)
        ck.le("(3.4) s_n <= 2J/delta", s[n], 2 * J / delta)
        ck.le("(3.4) s_n <= 2J*/delta (sharper)", s[n], 2 * Jstar / delta)
        filt_data.append((Avp, Avm, Bvp, Bvm))
    ck.zero("Parseval: sum|k|^2 = mean s_n^2", np.sum(k ** 2) - np.mean(s ** 2))
    ck.le("(3.4) sum_r |k(r)|^2 <= J/delta", float(np.sum(k ** 2)), J / delta)
    ck.le("Cauchy-Schwarz: sum|k| <= sqrt(L J/delta)", float(np.sum(np.abs(k))), math.sqrt(L * J / delta))

    # --- (i) final bound
    bound_i = C * (b_al / 2) ** (2 / 3) * zeta(a) ** (1 / 3) * L ** (1 - 2 * a / 3)
    ck.le("(i) delta^{3/2} <= G sqrt(J) L^{3/2-a}", delta ** 1.5, G * math.sqrt(J) * L ** (1.5 - a))
    ck.le("(i) delta <= C(b/2)^{2/3} zeta^{1/3} L^{1-2a/3}", delta, bound_i)
    out["bound_i"] = bound_i

    # --- (iii) gauge classes eta = 1 or eta = (-1)^i
    gauges = {"eta=1": np.ones(L), "eta=(-1)^i": (-1.0) ** jj}
    out["gauge"] = None
    for gname, eta in gauges.items():
        if all(eta[i] * eta[j] * prof.jp[d_ring(L, j - i)] <= 0 for i in range(L) for j in range(i + 1, L)):
            out["gauge"] = gname
            signs = np.array([eta[0] * eta[rr] * k[rr] for rr in range(L)])
            ck.nonpos("(iii) eta_i eta_j k(j-i) >= 0", -signs.min())
            Avp, Avm = apply_A(eta)
            A2 = np.vdot(Avp, Avp).real + np.vdot(Avm, Avm).real
            ck.zero("(iii) sum_r|k(r)| = 2<A_eta^2>", float(np.sum(np.abs(k))) - 2 * A2)
            ck.le("(iii) sum_r|k(r)| <= 2J/delta", float(np.sum(np.abs(k))), 2 * J / delta)
            ck.le("(iii) delta <= C sqrt(b zeta) L^{(1-a)/2}", delta,
                  C * math.sqrt(b_al * zeta(a)) * L ** ((1 - a) / 2))
            break

    # --- (iv) Fourier form
    a_hat = np.fft.fft(a_r)
    BF = float(np.mean(np.abs(a_hat)))
    ck.zero("Parseval: sum a_r k_r = mean a_hat_n s_n", np.dot(a_r, k) - np.mean(a_hat.real * s))
    ck.le("(iv) delta^2 <= L C zeta B_F", delta ** 2, L * J * BF)
    out["BF"] = BF

    # --- (ii) spectral filter (dense sectors only)
    if want_filter and len(stp) <= DENSE_MAX:
        wp, Vp = np.linalg.eigh(Hp.toarray())
        wm, Vm = np.linalg.eigh(Hm.toarray())
        ck.nonpos("all m=+-1 levels >= E0 + delta", E0 + delta - min(wp.min(), wm.min()))
        integ = {}
        for b in b_grid:
            sb = np.zeros(L)
            for n, (Avp, Avm, Bvp, Bvm) in enumerate(filt_data):
                tot = 0.0
                for vec, Vs, ws in ((Avp, Vp, wp), (Avm, Vm, wm), (Bvp, Vp, wp), (Bvm, Vm, wm)):
                    wts = np.abs(Vs.conj().T @ vec) ** 2
                    tot += float(np.sum(wts * erf(b * (ws - E0))))
                sb[n] = tot
            ck.nonpos("(ii) s_n - s_bn >= 0", float(np.max(sb - s)))
            ck.nonpos("(ii) s_n - s_bn <= s_n e^{-b^2 delta^2}", float(np.max(s - sb - s * math.exp(-(b * delta) ** 2))))
            kb = np.fft.ifft(sb).real
            def integrand(t, b=b):
                # e^{-t^2/4b^2}(e^{vt}-1)/t, written to avoid overflow at large t
                if t < 1e-8:
                    return v
                g = -t * t / (4 * b * b)
                return (math.exp(g + v * t) - math.exp(g)) / t
            I_exact = quad(integrand, 0, np.inf, limit=400)[0] / math.pi
            integ[b] = I_exact
            ck.le("(ii) sum|k_b| <= (1/pi) int e^{-t^2/4b^2}(e^{vt}-1)dt/t", float(np.sum(np.abs(kb))), I_exact)
            ck.le("(ii) that integral <= (2vb/sqrt(pi)) e^{v^2 b^2}", I_exact,
                  2 * v * b / math.sqrt(math.pi) * math.exp((v * b) ** 2))
            ck.le("(ii) sum|k-k_b| <= sqrt(LJ/delta) e^{-b^2 delta^2}", float(np.sum(np.abs(k - kb))),
                  math.sqrt(L * J / delta) * math.exp(-(b * delta) ** 2))
            rhs36 = G * L ** (1 - a) * (2 * v * b / math.sqrt(math.pi) * math.exp((v * b) ** 2)
                                         + math.sqrt(L * J / delta) * math.exp(-(b * delta) ** 2))
            ck.le("(ii) (3.6) delta <= G L^{1-a}[...]", delta, rhs36)

    out["eps_lin"] = eps_lin
    out["checks"] = ck.items
    out["all_ok"] = ck.all_ok()
    return out


# ---------------------------------------------------------------- LR check (full space)
def lr_check(L, prof, t_grid):
    a, C = prof.alpha, prof.C
    J = C * zeta(a)
    v = 4 * J
    st = np.arange(2 ** L, dtype=np.int64)
    H, _ = build_H(L, st, prof)
    w, V = np.linalg.eigh(H.toarray())
    sx = np.array([[0, 0.5], [0.5, 0]])
    sy = np.array([[0, -0.5j], [0.5j, 0]])
    szm = np.array([[0.5, 0], [0, -0.5]])

    def site_op(op, j):
        # bit j of the basis index is site j, bit value 1 = up, so each local factor uses
        # the order (down, up); site L-1 is the most significant kron factor.
        flip = np.array([[0, 1], [1, 0]])
        mats = [np.eye(2) for _ in range(L)]
        mats[j] = flip @ op @ flip   # convert (up,down) Pauli convention to (down,up) order
        out = np.array([[1.0]])
        for m in reversed(mats):
            out = np.kron(out, m)
        return out

    Sx = [site_op(sx, j) for j in range(L)]
    Sy = [site_op(sy, j) for j in range(L)]
    Sz = [site_op(szm, j) for j in range(L)]
    # consistency: H built from these operators equals the sparse H
    Hchk = np.zeros((2 ** L, 2 ** L), complex)
    for i in range(L):
        for j in range(i + 1, L):
            d = d_ring(L, j - i)
            Hchk += prof.jz[d] * Sz[i] @ Sz[j] + prof.jp[d] * (Sx[i] @ Sx[j] + Sy[i] @ Sy[j])
    res = {"L": L, "profile": prof.name, "alpha": a, "H_consistency": float(np.max(np.abs(Hchk - H.toarray())))}
    ck = Checks()
    ck.zero("operator H equals sparse H", res["H_consistency"], tol=1e-10)
    for t in t_grid:
        U = (V * np.exp(1j * w * t)) @ V.conj().T
        X = U @ Sx[0] @ U.conj().T
        mstar = 0.0
        sum_x = 0.0
        for j in range(L):
            cx = np.linalg.norm(X @ Sx[j] - Sx[j] @ X, 2)
            cy = np.linalg.norm(X @ Sy[j] - Sy[j] @ X, 2)
            cz = np.linalg.norm(X @ Sz[j] - Sz[j] @ X, 2)
            mstar += max(cx, cy, cz)
            sum_x += cx
        ck.le("(3.5) m*(t) <= e^{vt}/2", mstar, math.exp(v * t) / 2)
        ck.le("(3.5) sum_j ||[X(t),Sx_j]|| <= (e^{vt}-1)/2", sum_x, math.expm1(v * t) / 2)
        res.setdefault("trace", []).append({"t": t, "mstar": mstar, "sum_x": sum_x,
                                            "bound_sum_x": math.expm1(v * t) / 2})
    res["checks"] = ck.items
    res["all_ok"] = ck.all_ok()
    return res


# ---------------------------------------------------------------- (iv) monotone tails
def bf_check(alpha, C=1.0, Ls=(16, 64, 256, 1024, 4096, 16384)):
    rows = []
    ok = True
    for L in Ls:
        M = L // 2
        q1 = 2 * math.pi / L
        rr = np.arange(L)
        d = np.minimum(rr, L - rr)
        u = np.zeros(L)
        u[1:] = C * d[1:].astype(float) ** (-alpha)          # one sign, nonincreasing magnitude
        a_r = -u * (1 - np.cos(q1 * rr))
        a_r[0] = 0.0
        BF = float(np.mean(np.abs(np.fft.fft(a_r))))
        b_al = 2 ** (alpha - 1) * math.pi ** 2
        Vb = 16 * math.pi ** 2 * C / L ** 2 * float(np.sum(np.arange(1, M + 1, dtype=float) ** (1 - alpha)))
        HM = float(np.sum(1.0 / np.arange(1, M + 1)))
        bound = b_al * C * L ** (-alpha) + 0.5 * HM * Vb
        V_actual = float(np.sum(np.abs(np.roll(a_r, -1) - a_r)))
        ok &= (BF <= bound * (1 + 1e-12)) and (V_actual <= Vb * (1 + 1e-12))
        rows.append({"L": L, "BF": BF, "L*BF": L * BF, "bound": bound, "V": V_actual, "V_bound": Vb})
    return {"alpha": alpha, "rows": rows, "all_ok": bool(ok),
            "L*BF_decreasing": all(rows[i + 1]["L*BF"] < rows[i]["L*BF"] for i in range(len(rows) - 1))}


# ---------------------------------------------------------------- drivers
def jsonable(o):
    if isinstance(o, dict):
        return {str(k): jsonable(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)):
        return [jsonable(v) for v in o]
    if isinstance(o, (np.floating, np.integer, np.bool_)):
        return o.item()
    if isinstance(o, float) and (math.isinf(o) or math.isnan(o)):
        return str(o)
    return o


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["main", "random", "filter", "lr", "bf"])
    ap.add_argument("--Lmax", type=int, default=16)
    ap.add_argument("--alphas", type=str, default="1.2,1.5,1.6,1.75,2.0")
    ap.add_argument("--nrand", type=int, default=6)
    ap.add_argument("--samples", type=int, default=300)
    ap.add_argument("--out", type=str, required=True)
    ap.add_argument("--seed", type=int, default=20261205)
    args = ap.parse_args()
    alphas = [float(x) for x in args.alphas.split(",")]
    rng = np.random.default_rng(args.seed)
    t0 = time.time()
    results = {"mode": args.mode, "args": vars(args), "runs": []}

    if args.mode == "main":
        for a in alphas:
            profs = structured_profiles(a) + [random_profile(a, rng, af_bias=0.5 if i % 2 else 0.8,
                                                             tag=f"rand{i}") for i in range(args.nrand)]
            for p in profs:
                for L in range(8, args.Lmax + 1, 2):
                    r = ed_run(L, p)
                    r["profile_data"] = p.as_dict()
                    results["runs"].append(r)
                    print(f"[{time.time()-t0:7.1f}s] a={a} {p.name:22s} L={L:2d} unique={r['unique']}"
                          + (f" delta={r['delta']:.4g} ok={r['all_ok']}" if r['unique'] else ""), flush=True)
    elif args.mode == "random":
        for a in alphas:
            for sidx in range(args.samples):
                p = random_profile(a, rng, af_bias=rng.uniform(0.2, 0.9), tag=f"s{sidx}")
                for L in (8, 10):
                    r = ed_run(L, p)
                    if r["unique"]:
                        r["profile_data"] = p.as_dict()
                        results["runs"].append(r)
            print(f"[{time.time()-t0:7.1f}s] alpha={a} done", flush=True)
    elif args.mode == "filter":
        for a in alphas:
            J = zeta(a)
            v = 4 * J
            b_grid = [x / v for x in (0.05, 0.1, 0.25, 0.5, 1.0, 1.5)]
            profs = structured_profiles(a) + [random_profile(a, rng, tag=f"rand{i}") for i in range(args.nrand)]
            for p in profs:
                for L in (8, 10, 12):
                    r = ed_run(L, p, want_filter=True, b_grid=b_grid)
                    results["runs"].append(r)
                    print(f"[{time.time()-t0:7.1f}s] filter a={a} {p.name} L={L} unique={r['unique']}"
                          + (f" ok={r['all_ok']}" if r['unique'] else ""), flush=True)
    elif args.mode == "lr":
        for a in alphas:
            profs = structured_profiles(a)[:3] + [random_profile(a, rng, tag="rand0")]
            for p in profs:
                for L in (8,):
                    J = zeta(a)
                    v = 4 * J
                    r = lr_check(L, p, [x / v for x in (0.05, 0.2, 0.5, 1.0, 2.0)])
                    results["runs"].append(r)
                    print(f"[{time.time()-t0:7.1f}s] lr a={a} {p.name} L={L} ok={r['all_ok']}", flush=True)
    elif args.mode == "bf":
        for a in alphas:
            results["runs"].append(bf_check(a))

    # aggregate worst ratios
    worst = {}
    nfail = 0
    for r in results["runs"]:
        if r.get("all_ok") is False:
            nfail += 1
        for name, c in r.get("checks", {}).items():
            key = name
            val = c["ratio"] if c["type"] == "le" else c["resid"]
            if key not in worst or val > worst[key]["value"]:
                worst[key] = {"type": c["type"], "value": val, "ok": c["ok"],
                              "where": f"{r.get('profile')} a={r.get('alpha')} L={r.get('L')}"}
            if not c["ok"]:
                worst[key]["ok"] = False
    results["worst"] = worst
    results["n_runs"] = len(results["runs"])
    results["n_unique_runs"] = sum(1 for r in results["runs"] if r.get("unique", True))
    results["n_failed_runs"] = nfail
    results["elapsed_s"] = time.time() - t0
    with open(args.out, "w", encoding="utf-8") as f:
        json.dump(jsonable(results), f, indent=1)
    print(f"runs={results['n_runs']} unique={results['n_unique_runs']} failed={nfail} "
          f"elapsed={results['elapsed_s']:.1f}s")
    for k_, w_ in sorted(worst.items()):
        print(f"  {'OK ' if w_['ok'] else 'FAIL'} {w_['type']:4s} {w_['value']:.3e}  {k_}   [{w_['where']}]")


if __name__ == "__main__":
    main()
