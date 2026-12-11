# ED check of Theorem T3.1: summary

Ratios are lhs/rhs (must be <= 1); residual/violation rows must vanish.

| check | worst value | OK | where |
|---|---|---|---|
| `<psi|U psi> = 0 (momentum shift by pi)` | 1.7e-07 | yes | s181 a=2.0 L=10 (results_random.json) |
| `eps_lin direct = -(L/2) sum a_r k(r)` | 7.0e-14 | yes | rand1 a=1.2 L=16 (results_main.json) |
| `(3.3) delta <= eps_lin` | 0.984 | yes | heis_af a=1.75 L=8 (results_main.json) |
| `(3.3) eps_lin <= G L^{1-a} sum_{r!=0}|k|` | 0.777 | yes | xy_ferro a=2.0 L=18 (results_main.json) |
| `(3.2) delta(|A psi|^2+|A^+ psi|^2) <= <[A^+,[H,A]]>` | 0.998 | yes | s366 a=2.0 L=8 (results_random.json) |
| `(3.2) <[A^+,[H,A]]> <= (4/L) sum||h|| = 2J*` | 0.476 | yes | s362 a=1.6 L=8 (results_random.json) |
| `(3.4) s_n <= 2J/delta` | 0.162 | yes | xxz_ferroXY_afZ a=2.0 L=8 (results_main.json) |
| `(3.4) sum_r |k(r)|^2 <= J/delta` | 0.104 | yes | xy_ferro a=2.0 L=8 (results_main.json) |
| `(i) delta <= C(b/2)^{2/3} zeta^{1/3} L^{1-2a/3}` | 0.105 | yes | s354 a=2.0 L=8 (results_random.json) |
| `(iii) eta_i eta_j k(j-i) >= 0` | 0 | yes | xy_ferro a=1.2 L=8 (results_main.json) |
| `(iii) delta <= C sqrt(b zeta) L^{(1-a)/2}` | 0.133 | yes | s88 a=2.0 L=8 (results_random.json) |
| `(iv) delta^2 <= L C zeta B_F` | 0.029 | yes | s354 a=2.0 L=8 (results_random.json) |
| `(ii) s_n - s_bn <= s_n e^{-b^2 delta^2}` | 5.3e-20 | yes | heis_af a=1.2 L=8 (results_filter.json) |
| `(ii) sum|k_b| <= (1/pi) int e^{-t^2/4b^2}(e^{vt}-1)dt/t` | 0.187 | yes | heis_af a=2.0 L=8 (results_filter.json) |
| `(ii) sum|k-k_b| <= sqrt(LJ/delta) e^{-b^2 delta^2}` | 0.310 | yes | xy_ferro a=2.0 L=8 (results_filter.json) |
| `(3.5) sum_j ||[X(t),Sx_j]|| <= (e^{vt}-1)/2` | 0.413 | yes | xy_ferro a=2.0 L=8 (results_lr.json) |
| `(3.5) m*(t) <= e^{vt}/2` | 0.961 | yes | xy_ferro a=2.0 L=8 (results_lr.json) |

## Run counts

- results_main.json: runs=420, unique-ground-state runs=403, runs with a failed check=0
- results_random.json: runs=3266, unique-ground-state runs=3266, runs with a failed check=0
- results_filter.json: runs=144, unique-ground-state runs=137, runs with a failed check=0
- results_lr.json: runs=12, unique-ground-state runs=12, runs with a failed check=0

**All checks passed: True**

## All checks (worst values)

| check | type | worst | OK | where |
|---|---|---|---|---|
| `(3.2) <[A^+,[H,A]]> <= (4/L) sum||h|| = 2J*` | le | 0.476 | yes | s362 a=1.6 L=8 |
| `(3.2) delta(|A psi|^2+|A^+ psi|^2) <= <[A^+,[H,A]]>` | le | 0.998 | yes | s366 a=2.0 L=8 |
| `(3.3) delta <= eps_lin` | le | 0.984 | yes | heis_af a=1.75 L=8 |
| `(3.3) delta <= eps_lin (twist +)` | le | 0.984 | yes | heis_af a=1.75 L=8 |
| `(3.3) delta <= eps_lin (twist -)` | le | 0.984 | yes | heis_af a=1.75 L=8 |
| `(3.3) eps_lin <= G L^{1-a} sum_{r!=0}|k|` | le | 0.777 | yes | xy_ferro a=2.0 L=18 |
| `(3.4) s_n <= 2J*/delta (sharper)` | le | 0.332 | yes | s231 a=1.2 L=8 |
| `(3.4) s_n <= 2J/delta` | le | 0.162 | yes | xxz_ferroXY_afZ a=2.0 L=8 |
| `(3.4) sum_r |k(r)|^2 <= J/delta` | le | 0.104 | yes | xy_ferro a=2.0 L=8 |
| `(3.5) m*(t) <= e^{vt}/2` | le | 0.961 | yes | xy_ferro a=2.0 L=8 |
| `(3.5) sum_j ||[X(t),Sx_j]|| <= (e^{vt}-1)/2` | le | 0.413 | yes | xy_ferro a=2.0 L=8 |
| `(i) delta <= C(b/2)^{2/3} zeta^{1/3} L^{1-2a/3}` | le | 0.105 | yes | s354 a=2.0 L=8 |
| `(i) delta^{3/2} <= G sqrt(J) L^{3/2-a}` | le | 0.034 | yes | s354 a=2.0 L=8 |
| `(ii) (3.6) delta <= G L^{1-a}[...]` | le | 0.033 | yes | heis_af a=2.0 L=8 |
| `(ii) s_n - s_bn <= s_n e^{-b^2 delta^2}` | sign | 5.3e-20 | yes | heis_af a=1.2 L=8 |
| `(ii) s_n - s_bn >= 0` | sign | 3.9e-16 | yes | heis_af a=1.75 L=12 |
| `(ii) sum|k-k_b| <= sqrt(LJ/delta) e^{-b^2 delta^2}` | le | 0.310 | yes | xy_ferro a=2.0 L=8 |
| `(ii) sum|k_b| <= (1/pi) int e^{-t^2/4b^2}(e^{vt}-1)dt/t` | le | 0.187 | yes | heis_af a=2.0 L=8 |
| `(ii) that integral <= (2vb/sqrt(pi)) e^{v^2 b^2}` | le | 0.547 | yes | heis_af a=1.75 L=8 |
| `(iii) delta <= C sqrt(b zeta) L^{(1-a)/2}` | le | 0.133 | yes | s88 a=2.0 L=8 |
| `(iii) eta_i eta_j k(j-i) >= 0` | sign | 0 | yes | xy_ferro a=1.2 L=8 |
| `(iii) sum_r|k(r)| <= 2J/delta` | le | 0.162 | yes | xxz_ferroXY_afZ a=2.0 L=8 |
| `(iii) sum_r|k(r)| = 2<A_eta^2>` | zero | 2.7e-15 | yes | unfrustrated_af a=1.5 L=14 |
| `(iv) delta^2 <= L C zeta B_F` | le | 0.029 | yes | s354 a=2.0 L=8 |
| `2<A_q^+ A_q> = s_n` | zero | 1.3e-13 | yes | rand1 a=1.2 L=16 |
| `<psi|U psi> = 0 (momentum shift by pi)` | zero | 1.7e-07 | yes | s181 a=2.0 L=10 |
| `<psi|U^-1 psi> = 0` | zero | 1.7e-07 | yes | s181 a=2.0 L=10 |
| `Cauchy-Schwarz: sum|k| <= sqrt(L J/delta)` | le | 0.311 | yes | xy_ferro a=2.0 L=8 |
| `J* <= J = C zeta(alpha)` | le | 0.932 | yes | xy_ferro a=2.0 L=18 |
| `Parseval: sum a_r k_r = mean a_hat_n s_n` | zero | 1.7e-16 | yes | unfrustrated_af a=1.2 L=18 |
| `Parseval: sum|k|^2 = mean s_n^2` | zero | 6.7e-16 | yes | rand3 a=1.2 L=16 |
| `[A,A^+]=0: <A^+A> = <AA^+>` | zero | 0 | yes | heis_af a=1.2 L=8 |
| `all m=+-1 levels >= E0 + delta` | sign | 5.3e-15 | yes | xy_ferro a=1.2 L=12 |
| `eps_lin direct = -(L/2) sum a_r k(r)` | zero | 7.0e-14 | yes | rand1 a=1.2 L=16 |
| `k even: k(r)=k(L-r)` | zero | 1.1e-11 | yes | j2_dominant_af a=1.2 L=18 |
| `mean of s_n = 1/2` | zero | 2.2e-16 | yes | s45 a=1.2 L=10 |
| `operator H equals sparse H` | zero | 0 | yes | heis_af a=1.2 L=8 |
| `s_n >= 0` | sign | 4.4e-16 | yes | heis_af a=2.0 L=16 |
| `s_n real` | zero | 1.3e-11 | yes | j2_dominant_af a=1.2 L=18 |
| `translation invariance of k` | zero | 1.1e-11 | yes | j2_dominant_af a=1.2 L=18 |
| `|Jp(d)| chi_r <= C b_alpha L^{-alpha}` | le | 0.990 | yes | xy_ferro a=2.0 L=18 |

## Part (iv): monotone one-sign tails (no ED)

| alpha | L | B_F | L*B_F | explicit bound on B_F |
|---|---|---|---|---|
| 1.1 | 16 | 3.540e-01 | 5.663e+00 | 6.387e+00 |
| 1.1 | 64 | 7.755e-02 | 4.963e+00 | 2.056e+00 |
| 1.1 | 256 | 1.688e-02 | 4.323e+00 | 5.949e-01 |
| 1.1 | 1024 | 3.675e-03 | 3.763e+00 | 1.615e-01 |
| 1.1 | 4096 | 7.998e-04 | 3.276e+00 | 4.209e-02 |
| 1.1 | 16384 | 1.741e-04 | 2.852e+00 | 1.067e-02 |
| 1.1 | bounds hold: True | L*B_F decreasing: True | | |
| 1.2 | 16 | 3.066e-01 | 4.905e+00 | 5.598e+00 |
| 1.2 | 64 | 5.858e-02 | 3.749e+00 | 1.604e+00 |
| 1.2 | 256 | 1.111e-02 | 2.843e+00 | 4.079e-01 |
| 1.2 | 1024 | 2.104e-03 | 2.155e+00 | 9.680e-02 |
| 1.2 | 4096 | 3.987e-04 | 1.633e+00 | 2.201e-02 |
| 1.2 | 16384 | 7.554e-05 | 1.238e+00 | 4.861e-03 |
| 1.2 | bounds hold: True | L*B_F decreasing: True | | |
| 1.5 | 16 | 2.028e-01 | 3.246e+00 | 3.882e+00 |
| 1.5 | 64 | 2.583e-02 | 1.653e+00 | 8.050e-01 |
| 1.5 | 256 | 3.236e-03 | 8.285e-01 | 1.423e-01 |
| 1.5 | 1024 | 4.047e-04 | 4.144e-01 | 2.292e-02 |
| 1.5 | 4096 | 5.059e-05 | 2.072e-01 | 3.491e-03 |
| 1.5 | 16384 | 6.323e-06 | 1.036e-01 | 5.131e-04 |
| 1.5 | bounds hold: True | L*B_F decreasing: True | | |
| 1.8 | 16 | 1.425e-01 | 2.281e+00 | 2.828e+00 |
| 1.8 | 64 | 1.309e-02 | 8.378e-01 | 4.472e-01 |
| 1.8 | 256 | 1.101e-03 | 2.818e-01 | 5.819e-02 |
| 1.8 | 1024 | 9.109e-05 | 9.328e-02 | 6.726e-03 |
| 1.8 | 4096 | 7.518e-06 | 3.079e-02 | 7.210e-04 |
| 1.8 | 16384 | 6.201e-07 | 1.016e-02 | 7.343e-05 |
| 1.8 | bounds hold: True | L*B_F decreasing: True | | |
| 2.0 | 16 | 1.304e-01 | 2.086e+00 | 2.355e+00 |
| 2.0 | 64 | 9.495e-03 | 6.077e-01 | 3.223e-01 |
| 2.0 | 256 | 6.212e-04 | 1.590e-01 | 3.587e-02 |
| 2.0 | 1024 | 3.961e-05 | 4.056e-02 | 3.518e-03 |
| 2.0 | 4096 | 2.499e-06 | 1.023e-02 | 3.178e-04 |
| 2.0 | 16384 | 1.569e-07 | 2.570e-03 | 2.711e-05 |
| 2.0 | bounds hold: True | L*B_F decreasing: True | | |
