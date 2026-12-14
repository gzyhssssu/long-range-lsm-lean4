#!/usr/bin/env python3
"""Dense checks of the geometry-independent statement, for spin S = 1/2, 1, 3/2 and position-dependent couplings.

H = sum_{i<j} Jz_ij Sz_i Sz_j + Jp_ij (Sx_i Sx_j + Sy_i Sy_j) with random real Jz_ij, Jp_ij (no translation
invariance), J = max_i sum_j ||h_ij||, unique ground state with gap d, z = <U>, U = exp(2 pi i/L sum_j j Sz_j):
  (a) |F psi|^2 <= (4 S^2 J/d) sum f^2                         (mixed x/y linear field)
  (b) Var T_kappa <= S^4 (192 J^2/d^2 + 24 J/d) sum kappa^2
  (c) d <= 8 S J
  (d) d (1-|z|^2) <= X_c + X_s
  (e) 1-|z|^2 <= 192 S^4 (1+S) J^2 W / d^4,   W = sum_{i!=j} Jp_ij^2 2(1-cos(2 pi (i-j)/L))
Translation-invariant rings with half-odd-integer S must in addition have z = 0.
"""
import json, sys
import numpy as np
from ed_check_t31 import Checks


def spin(S):
    d = int(2 * S + 1); m = S - np.arange(d)
    p = np.diag(np.sqrt(S * (S + 1) - m[1:] * (m[1:] + 1)), 1)
    return (p + p.T) / 2, (p - p.T) / 2j, np.diag(m)


def site(op, j, L):
    d = op.shape[0]
    return np.kron(np.kron(np.eye(d ** j), op), np.eye(d ** (L - 1 - j)))


def run(S, L, Jz, Jp, rng, ti, name, ck, stats):
    ops = [[site(o, j, L) for j in range(L)] for o in spin(S)]
    X, Y, Z = ops
    o1 = spin(S)
    zz = np.kron(o1[2], o1[2]); kk = (np.kron(o1[0], o1[0]) + np.kron(o1[1], o1[1])).real
    H = np.zeros_like(X[0]); inc = np.zeros(L)
    for i in range(L):
        for j in range(i + 1, L):
            H = H + Jz[i, j] * Z[i] @ Z[j] + Jp[i, j] * (X[i] @ X[j] + (Y[i] @ Y[j]).real)
            n = np.abs(np.linalg.eigvalsh(Jz[i, j] * zz + Jp[i, j] * kk)).max()
            inc[i] += n; inc[j] += n
    w, V = np.linalg.eigh(H); d = w[1] - w[0]; J = inc.max(); stats["runs"] += 1
    if d < 1e-6:
        return
    stats["unique"] += 1
    psi = V[:, 0].astype(complex)
    f = rng.standard_normal(L); e = rng.integers(0, 2, L)
    F = sum(f[i] * (X[i] if e[i] else Y[i]) for i in range(L))
    ck.le("(a) linear field", np.linalg.norm(F @ psi) ** 2, 4 * S ** 2 * J / d * np.sum(f ** 2))
    ck.le("(c) d <= 8SJ", d, 8 * S * J)
    tot, W = 0.0, 0.0
    jj = np.arange(L)
    for q in (np.cos(2 * np.pi * jj / L), np.sin(2 * np.pi * jj / L)):
        k = Jp * (q[:, None] - q[None, :])
        T = sum(k[i, j] * X[i] @ Y[j] for i in range(L) for j in range(L) if i != j)
        t2 = np.linalg.norm(T @ psi) ** 2
        ck.le("(b) variance, physical current", t2, S ** 4 * (192 * J ** 2 / d ** 2 + 24 * J / d) * np.sum(k ** 2))
        phi = (np.diag(sum(q[j] * Z[j] for j in range(L)))) * psi
        x = np.vdot(phi, H @ phi - w[0] * phi).real
        ck.le("d X_q <= |T_q psi|^2", d * x, t2)
        tot += x; W += np.sum(k ** 2)
    kr = rng.standard_normal((L, L)) * (1 - np.eye(L))
    T = sum(kr[i, j] * X[i] @ Y[j] for i in range(L) for j in range(L) if i != j)
    v = np.linalg.norm(T @ psi - np.vdot(psi, T @ psi) * psi) ** 2
    ck.le("(b) variance, random kappa", v, S ** 4 * (192 * J ** 2 / d ** 2 + 24 * J / d) * np.sum(kr ** 2))
    z = np.vdot(psi, np.exp(2j * np.pi / L * np.diag(sum((j + 1) * Z[j] for j in range(L)))) * psi)
    ck.le("(d) d(1-|z|^2) <= X_c+X_s", d * (1 - abs(z) ** 2), tot)
    ck.le("(e) final bound", 1 - abs(z) ** 2, 192 * S ** 4 * (1 + S) * J ** 2 * W / d ** 4)
    th = rng.uniform(-np.pi, np.pi, L); tot = W = 0.0          # arbitrary twist angles
    for q in (np.cos(th), np.sin(th)):
        phi = np.diag(sum(q[j] * Z[j] for j in range(L))) * psi
        tot += np.vdot(phi, H @ phi - w[0] * phi).real
        W += np.sum((Jp * (q[:, None] - q[None, :])) ** 2)
    ph = np.exp(1j * np.diag(sum(th[j] * Z[j] for j in range(L))))
    u, v = ph * psi, ph.conj() * psi
    eps = 0.5 * (np.vdot(u, H @ u) + np.vdot(v, H @ v)).real - w[0]
    zt = np.vdot(psi, u)
    ck.zero("random angles: eps = X_c+X_s", eps - tot, tol=1e-9)
    ck.zero("random angles: z real", zt.imag, tol=1e-7)
    ck.le("random angles: d(1-z^2) <= eps", d * (1 - abs(zt) ** 2), eps)
    ck.le("random angles: eps <= K J^2 W/d^3", eps, 192 * S ** 4 * (1 + S) * J ** 2 * W / d ** 3)
    if ti and (2 * S) % 2 == 1:
        ck.zero("z = 0 (ring, half-odd-integer S)", abs(z), tol=1e-7)


def main(out):
    rng = np.random.default_rng(20261212); res = {}
    for S, sizes, n in ((0.5, (4, 6), 300), (0.5, (8,), 60), (1.0, (4,), 200), (1.0, (6,), 6), (1.5, (4,), 60)):
        ck, stats = Checks(), {"runs": 0, "unique": 0}
        for L in sizes:
            for s in range(n):
                a = rng.uniform(1.05, 2.0)
                kind = ("random", "open", "ring")[s % 3]
                D = np.abs(np.subtract.outer(np.arange(L), np.arange(L))).astype(float)
                if kind == "ring":
                    D = np.minimum(D, L - D)
                np.fill_diagonal(D, 1.0)
                if kind == "random":
                    A, B = rng.uniform(-1, 1, (2, L, L))
                else:                       # distance-dependent signs
                    u, v = rng.uniform(-1, 1, (2, L)); A, B = u[D.astype(int)], v[D.astype(int)]
                A, B = [(np.triu(M, 1) + np.triu(M, 1).T) * D ** -a for M in (A, B)]
                run(S, L, A, B, rng, kind == "ring", kind, ck, stats)
        key = f"S={S} L={sizes}"; res[key] = {"stats": stats, "checks": ck.items, "ok": ck.all_ok()}
        print(key, stats, "ok" if ck.all_ok() else "FAIL")
        for n_, c in ck.items.items():
            print("   %.3g  %s" % (c.get("ratio", c.get("resid")), n_))
    json.dump(res, open(out, "w"), default=lambda o: bool(o) if isinstance(o, np.bool_) else float(o))


if __name__ == "__main__":
    main(sys.argv[1])
