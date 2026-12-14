#!/usr/bin/env python3
"""XXZ chain with ferromagnetic nearest-neighbour and antiferromagnetic 1/r^alpha tail exchange
(Balchin-Grosfeld-Ginossar, arXiv:2611.26741, Eq. (1)): gap, twist cost and |z|=|<U>| on rings and open chains."""
import json, math, sys
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sla
from ed_check_t31 import sector_states


def ham(L, nup, alpha, beta, ring):
    st = sector_states(L, nup); n = len(st)
    bits = ((st[:, None] >> np.arange(L)) & 1).astype(np.int8); sz = bits - 0.5
    diag = np.zeros(n); R, C, V = [], [], []
    for i in range(L):
        for j in range(i + 1, L):
            d = min(j - i, L - j + i) if ring else j - i
            g = (-1.0 if d == 1 else 1.0) * d ** -alpha
            diag += beta * g * sz[:, i] * sz[:, j]
            s = np.nonzero(bits[:, i] != bits[:, j])[0]
            R.append(np.searchsorted(st, st[s] ^ ((1 << i) | (1 << j)))); C.append(s); V.append(np.full(len(s), g / 2))
    H = sp.diags(diag).tocsr() + sp.csr_matrix((np.concatenate(V), (np.concatenate(R), np.concatenate(C))), shape=(n, n))
    return H, sz


def low(H, k):
    if H.shape[0] < 1500:
        w, v = np.linalg.eigh(H.toarray()); return w[:k], v[:, :k]
    w, v = sla.eigsh(H, k=k, which="SA", tol=1e-11, ncv=40); o = np.argsort(w); return w[o], v[:, o]


out = []
alpha, beta, Lmax = 1 / float(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3])
for ring in (True, False):
    for L in range(6, Lmax + 1, 2):
        H, sz = ham(L, L // 2, alpha, beta, ring); w, v = low(H, 4)
        w1 = [low(ham(L, L // 2 + m, alpha, beta, ring)[0], 1)[0][0] for m in (1, 2)]
        psi = v[:, 0]; ph = np.exp(2j * np.pi / L * (sz @ np.arange(1, L + 1)))
        z = np.vdot(psi, ph * psi); up = ph * psi; um = ph.conj() * psi
        eps = 0.5 * (np.vdot(up, H @ up) + np.vdot(um, H @ um)).real - w[0]
        r = dict(ring=ring, L=L, E0=w[0], m0=list(w[1:] - w[0]), m1=w1[0] - w[0], m2=w1[1] - w[0], z=z.real, eps=eps)
        out.append(r)
        print("ring" if ring else "open", L, "E0=%.6f" % w[0], "m0 gaps", np.round(w[1:] - w[0], 4), "m=1: %.4f m=2: %.4f" % (w1[0] - w[0], w1[1] - w[0]),
              "z=%.4f eps=%.4f" % (z.real, eps), flush=True)
json.dump(out, open(sys.argv[4], "w"), default=float)
