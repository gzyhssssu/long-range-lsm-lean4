#!/usr/bin/env python3
"""Exact-diagonalization checks of the current-fluctuation proof (all alpha > 1, arbitrary signs).

Model and helpers are those of ed_check_t31.py.  Sites 0..L-1, q_j = cos or sin of 2 pi j/L,
  Q_q = sum_j q_j Sz_j,   T_q = i[Q_q,H] = sum_{i!=j} kappa_ij Sx_i Sy_j,   kappa_ij = Jp(d_ij)(q_i-q_j),
  X_q = <Q_q(H-E0)Q_q>,   S = sum_{q=c,s} sum_{i!=j} kappa_ij^2,   Js = max_i sum_j ||h_ij||.
Every inequality of the proof is recorded as lhs/rhs (must be <= 1), every identity as a residual.

Modes:
    sector   chain  delta <= X_c+X_s <= (|T_c psi|^2+|T_s psi|^2)/delta <= ...  (m=0 sector, L up to Lmax)
    cut      cut currents T_A, mixed linear fields, bond inequality, bipartition average (full space, L<=10)
"""
import argparse, json, math, time
import numpy as np
import scipy.sparse as sp
from scipy.special import zeta
from ed_check_t31 import (Profile, Checks, env, structured_profiles, random_profile, sector_states,
                          build_H, lowest, hnorm, d_ring, RMAX)


def sign_profiles(alpha):
    """Extremal frustrated profiles: |Jp| on the envelope with erratic signs, no or weak Jz."""
    e = env(alpha)
    r = np.arange(RMAX + 1)
    s3 = np.where(r % 3 == 0, -1.0, 1.0)
    s4 = np.where((r // 2) % 2 == 0, 1.0, -1.0)
    return [Profile("xy_af", alpha, 1.0, 0 * e, e), Profile("xy_sign3", alpha, 1.0, 0 * e, s3 * e),
            Profile("xy_sign4", alpha, 1.0, 0 * e, s4 * e)]


def bonds(L, prof):
    return [(i, j, prof.jz[d_ring(L, j - i)], prof.jp[d_ring(L, j - i)])
            for i in range(L) for j in range(i + 1, L)]


def ground(L, prof):
    """lowest level of every m>=0 sector; returns unique?, delta, E0, (st,H,sz,psi) of m=0."""
    M, lows = L // 2, []
    for nup in range(M, L + 1):
        st = sector_states(L, nup)
        H, sz = build_H(L, st, prof)
        w, V = lowest(H, 3 if nup == M else 1)
        if nup == M:
            keep, w0 = (st, H, sz, V[:, 0]), w
        else:
            lows.append(w[0])
    E0 = min(w0[0], min(lows)); tol = 1e-7 * max(1.0, abs(E0))
    e1 = w0[1] if len(w0) > 1 else math.inf
    ok = w0[0] - E0 <= tol and e1 - w0[0] > tol and min(lows) - w0[0] > tol
    return ok, min(e1, min(lows)) - w0[0], w0[0], keep


def kappa(L, prof, q):
    return np.array([[0.0 if i == j else prof.jp[d_ring(L, j - i)] * (q[i] - q[j]) for j in range(L)]
                     for i in range(L)])


def sector_run(L, prof):
    a, C = prof.alpha, prof.C
    ok, dl, E0, (st, H, sz, psi) = ground(L, prof)
    out = {"L": L, "profile": prof.name, "alpha": a, "unique": bool(ok)}
    if not ok:
        return out
    psi = psi / np.linalg.norm(psi)
    res = float(np.linalg.norm(H @ psi - E0 * psi))
    vt = 1e-8 + 10 * res / dl
    ck = Checks()
    Js = sum(hnorm(prof.jz[d_ring(L, j)], prof.jp[d_ring(L, j)]) for j in range(1, L))
    J = C * zeta(a)
    jj = np.arange(L)
    X, N2, S = 0.0, 0.0, 0.0
    for q in (np.cos(2 * np.pi * jj / L), np.sin(2 * np.pi * jj / L)):
        k = kappa(L, prof, q)
        phi = (sz @ q) * psi
        w = H @ phi - E0 * phi                    # (H-E0)Q psi = i T psi up to a phase
        x, n2 = float(phi @ w), float(w @ w)
        # f-sum identity  X_q = -1/2 sum_{i<j} Jp (q_i-q_j)^2 <K_ij>,  and  w = -i T_q psi  checked directly
        t = np.zeros(len(psi)); f = 0.0
        bits = (sz > 0)
        for i in range(L):
            for j in range(i + 1, L):
                jp = prof.jp[d_ring(L, j - i)]
                src = np.nonzero(bits[:, i] != bits[:, j])[0]
                tgt = np.searchsorted(st, st[src] ^ ((1 << i) | (1 << j)))
                f += -0.5 * jp * (q[i] - q[j]) ** 2 * 0.5 * float(psi[src] @ psi[tgt])
                sgn = np.where(bits[src, i], 1.0, -1.0)      # S-_i S+_j minus S+_i S-_j
                t[tgt] += 0.5 * k[i, j] * sgn * psi[src]
        ck.zero("f-sum identity for X_q", x - f, tol=vt)
        ck.zero("[H,Q_q] psi = -i T_q psi", min(np.linalg.norm(w - t), np.linalg.norm(w + t)), tol=vt)
        ck.le("delta X_q <= |T_q psi|^2", dl * x, n2)
        var_bound = (12 * Js ** 2 / dl ** 2 + 1.5 * Js / dl) * np.sum(k ** 2)
        ck.le("Var T_q <= (12 J^2/d^2 + 3J/2d) sum kappa^2", n2, var_bound)
        X += x; N2 += n2; S += float(np.sum(k ** 2))
    M = L // 2
    S2 = 8 * np.pi ** 2 * C ** 2 / L * sum(d ** (2 - 2 * a) for d in range(1, M + 1))
    ck.le("delta <= X_c+X_s", dl, X)
    ck.le("delta <= 4J", dl, 4 * Js)
    ck.le("S <= (8 pi^2 C^2/L) sum d^{2-2a}", S, S2)
    ck.le("delta^4 <= 18 J^2 S", dl ** 4, 18 * Js ** 2 * S)
    ck.le("Theorem: delta^4 <= 144 pi^2 C^2 J^2/L sum d^{2-2a}", dl ** 4, 18 * J ** 2 * S2)
    out.update(delta=dl, eps_lin=X, T2=N2, S=S, Js=Js, checks=ck.items, all_ok=ck.all_ok())
    return out


# ------------------------------------------------------------------ full-space checks of the variance bound
def full_ops(L):
    n = 2 ** L; idx = np.arange(n)
    sx, sy = [], []
    for j in range(L):
        up = (idx >> j) & 1
        tgt = idx ^ (1 << j)
        sx.append(sp.csr_matrix((np.full(n, 0.5), (tgt, idx)), shape=(n, n)))
        sy.append(sp.csr_matrix((np.where(up == 1, 0.5j, -0.5j), (tgt, idx)), shape=(n, n)))
    sz = [sp.diags(((idx >> j) & 1) - 0.5).tocsr() for j in range(L)]
    return sx, sy, sz


def cut_run(L, prof, rng, ncut, ops):
    ok, dl, E0, (st, _, _, p0) = ground(L, prof)
    out = {"L": L, "profile": prof.name, "alpha": prof.alpha, "unique": bool(ok)}
    if not ok:
        return out
    sx, sy, sz = ops
    n = 2 ** L
    psi = np.zeros(n, complex); psi[st] = p0 / np.linalg.norm(p0)
    h = {(i, j): jz * (sz[i] @ sz[j]) + jp * (sx[i] @ sx[j] + sy[i] @ sy[j]) for i, j, jz, jp in bonds(L, prof)}
    hn = {(i, j): hnorm(jz, jp) for i, j, jz, jp in bonds(L, prof)}
    H = sum(h.values())
    Js = sum(hnorm(prof.jz[d_ring(L, j)], prof.jp[d_ring(L, j)]) for j in range(1, L))
    ck = Checks(); vt = 1e-8 + 10 * float(np.linalg.norm(H @ psi - E0 * psi)) / dl
    ev = lambda A: np.vdot(psi, A @ psi)
    jj = np.arange(L)
    q = np.cos(2 * np.pi * jj / L)
    Q = sum(q[j] * sz[j] for j in range(L))
    # arbitrary zero-diagonal kappa as well: the variance lemma needs only its l2 norm
    for tag, k in (("physical", kappa(L, prof, q)), ("random", rng.standard_normal((L, L)) * (1 - np.eye(L)))):
        T = sum(k[i, j] * (sx[i] @ sy[j]) for i in range(L) for j in range(L) if i != j)
        if tag == "physical":
            ck.zero("i[Q,H] = T (operator)", abs(1j * (Q @ H - H @ Q) - T).max())
            ck.zero("<T> = 0", abs(ev(T)), tol=vt)
        var = lambda A: np.linalg.norm(A @ psi - ev(A) * psi) ** 2
        ck.le("Var T <= (12 J^2/d^2 + 3J/2d) sum kappa^2 (%s)" % tag, var(T),
              (12 * Js ** 2 / dl ** 2 + 1.5 * Js / dl) * np.sum(k ** 2))
        if L <= 6:                      # exact average over all 2^L bipartitions
            cuts = [np.array([(c >> i) & 1 for i in range(L)]) for c in range(2 ** L)]
        else:
            cuts = [rng.integers(0, 2, L) for _ in range(ncut)]
        vs = []; Tsum = 0 * T
        for eps in cuts:
            kA = k * np.outer(eps, 1 - eps)
            P = [sx[i] if eps[i] else sy[i] for i in range(L)]
            TA = sum((kA[i, j] * (P[i] @ P[j]) for i in range(L) for j in range(L) if kA[i, j] != 0), 0 * T)
            Tsum = Tsum + TA
            s2 = float(np.sum(kA ** 2)); v = var(TA); vs.append(v)
            if s2 == 0:
                continue
            dc = ev(TA @ (H @ TA - TA @ H) - (H @ TA - TA @ H) @ TA).real
            ck.le("2 delta Var T_A <= <[T_A,[H,T_A]]>", 2 * dl * v, dc)
            ck.le("<[T_A,[H,T_A]]> <= (6J^2/d + 3J/4) sum kA^2", dc, (6 * Js ** 2 / dl + 0.75 * Js) * s2)
            f = rng.standard_normal(L)
            F = sum(f[i] * P[i] for i in range(L))
            ck.le("|F psi|^2 <= (J/d) sum f^2 (mixed x/y field)", np.linalg.norm(F @ psi) ** 2, Js / dl * np.sum(f ** 2))
            u, v2 = rng.choice(L, 2, replace=False); u, v2 = min(u, v2), max(u, v2)
            hb = h[(u, v2)]
            sym = kA + kA.T
            Fu = sum(sym[u, j] * P[j] for j in range(L) if j not in (u, v2))
            Fv = sum(sym[v2, j] * P[j] for j in range(L) if j not in (u, v2))
            kk = sym[u, v2]
            b = abs(ev(TA @ (hb @ TA - TA @ hb) - (hb @ TA - TA @ hb) @ TA))
            nu, nv = np.linalg.norm(Fu @ psi), np.linalg.norm(Fv @ psi)
            ck.le("bond: |<[T_A,[h,T_A]]>| <= |h|(|Fu|+|Fv|+|k|/2)^2", b, hn[(u, v2)] * (nu + nv + abs(kk) / 2) ** 2)
            ck.le("bond, last form: <= 3|h|(|Fu|^2+|Fv|^2+k^2/4)", b, 3 * hn[(u, v2)] * (nu ** 2 + nv ** 2 + kk ** 2 / 4))
        if L <= 6:
            ck.zero("T = 4 E_A T_A", abs(4 * Tsum / len(cuts) - T).max())
            ck.le("Var T <= 16 E_A Var T_A", var(T), 16 * np.mean(vs))
    out.update(delta=dl, Js=Js, checks=ck.items, all_ok=ck.all_ok())
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["sector", "cut"])
    ap.add_argument("--alphas", default="1.1,1.2,1.35,1.5,1.75,2.0")
    ap.add_argument("--Lmin", type=int, default=4); ap.add_argument("--Lmax", type=int, default=16)
    ap.add_argument("--nrand", type=int, default=6); ap.add_argument("--ncut", type=int, default=6)
    ap.add_argument("--seed", type=int, default=20261212); ap.add_argument("--out", required=True)
    z = ap.parse_args()
    rng = np.random.default_rng(z.seed); runs = []; t0 = time.time()
    for a in map(float, z.alphas.split(",")):
        profs = structured_profiles(a) + sign_profiles(a) + [random_profile(a, rng, tag=f"rand{i}") for i in range(z.nrand)]
        for L in range(z.Lmin, z.Lmax + 1, 2):
            ops = full_ops(L) if z.mode == "cut" else None
            for p in profs:
                r = sector_run(L, p) if z.mode == "sector" else cut_run(L, p, rng, z.ncut, ops)
                runs.append(r)
                if r["unique"] and not r["all_ok"]:
                    print("FAIL", L, a, p.name, [(n, c) for n, c in r["checks"].items() if not c["ok"]], flush=True)
        print(f"alpha={a} done, {time.time()-t0:.0f}s", flush=True)
    worst = {}
    for r in runs:
        for n, c in r.get("checks", {}).items():
            v = c.get("ratio", c.get("resid"))
            if n not in worst or v > worst[n][0]:
                worst[n] = (v, c["type"], f"{r['profile']} a={r['alpha']} L={r['L']}")
    uniq = [r for r in runs if r["unique"]]
    print(f"runs={len(runs)} unique={len(uniq)} failed={sum(not r['all_ok'] for r in uniq)}")
    for n, w in worst.items():
        print(f"{w[0]:.3g}\t{w[1]}\t{n}\t{w[2]}")
    json.dump({"args": vars(z), "runs": runs, "worst": worst}, open(z.out, "w"), default=lambda o: bool(o) if isinstance(o, np.bool_) else float(o))


if __name__ == "__main__":
    main()
