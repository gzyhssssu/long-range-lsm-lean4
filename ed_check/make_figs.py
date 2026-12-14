#!/usr/bin/env python3
"""Figures and table of the paper from results_sector.json, results_cut.json, results_general.json."""
import json, math
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
plt.rcParams.update({"font.size": 8, "font.family": "serif", "mathtext.fontset": "cm", "axes.linewidth": 0.6,
                     "xtick.direction": "in", "ytick.direction": "in", "legend.frameon": False, "legend.fontsize": 7})
BLUE, ORANGE, GRAY = "#2563A5", "#C4620A", "#7D8794"

# ---- Fig. 1: exponents
fig, ax = plt.subplots(figsize=(3.4, 2.2))
ax.axvspan(1, 2, color="#EEF0F3", lw=0)
a = np.linspace(1, 3, 2001)
ax.plot(a[a >= 2], a[a >= 2] - 2, color=GRAY, lw=1.6)
new = np.maximum(np.where(a <= 1.5, (a - 1) / 2, 0.25), np.minimum(2 * a / 3 - 1, 1 / 3))
m = a <= 7 / 3
ax.plot(a[m], new[m], color=BLUE, lw=1.8)
m = (a >= 1.5) & (a <= 2.5)
ax.plot(a[m], np.minimum((a[m] - 1) / 2, 0.5), color=ORANGE, lw=1.5, ls=(0, (4, 2)))
ax.text(1.04, 0.64, "no bound from\nbond-by-bond estimates", fontsize=7, color="#4A525C", va="center")
ax.text(2.42, 0.17, "bond by bond", fontsize=7, color=GRAY, rotation=0)
ax.text(1.28, 0.06, "arbitrary signs", fontsize=7, color=BLUE)
ax.text(1.30, 0.40, "unfrustrated", fontsize=7, color=ORANGE)
ax.annotate("", xy=(1.72, 0.365), xytext=(1.60, 0.40), arrowprops=dict(arrowstyle="-", color=ORANGE, lw=0.6))
ax.set(xlim=(1, 3), ylim=(0, 0.8), xlabel=r"$\alpha$", ylabel=r"$p$ in $\delta=O(L^{-p})$")
ax.set_xticks([1, 1.5, 2, 2.5, 3])
fig.tight_layout(pad=0.3); fig.savefig("../fig_rates.pdf"); fig.savefig("fig_rates.png", dpi=200)

# ---- Fig. 2: ED
R = json.load(open("results_sector.json")); U = [r for r in R["runs"] if r["unique"]]
fig, (ax, bx) = plt.subplots(2, 1, figsize=(3.4, 4.1))
y = np.array([r["T2"] / r["S"] for r in U]); L = np.array([r["L"] for r in U]); al = np.array([r["alpha"] for r in U])
rng = np.random.default_rng(0)
for t, c, lab in (((al <= 1.2), BLUE, r"$\alpha\leq1.2$"), ((al > 1.2) & (al < 1.6), "#128070", r"$1.35\leq\alpha\leq1.5$"), ((al > 1.6), ORANGE, r"$\alpha\geq1.75$")):
    ax.scatter(L[t] + rng.uniform(-.45, .45, t.sum()), y[t], s=5, lw=0, color=c, alpha=.75, label=lab)
ax.set(yscale="log", xlabel=r"$L$", ylabel=r"$(\mathrm{Var}\,T_{Q_c}+\mathrm{Var}\,T_{Q_s})/W$", ylim=(3e-3, 4)); ax.set_xticks(range(4, 19, 2))
ax.legend(loc="upper center", ncol=3, handletextpad=0.1, columnspacing=0.8, markerscale=1.6)
ax.text(0.02, 0.05, "(a)", transform=ax.transAxes)
P = sorted((r for r in U if r["profile"] == "xy_af" and r["alpha"] == 1.2), key=lambda r: r["L"])
l = [r["L"] for r in P]
bx.plot(l, [r["T2"] / r["delta"] for r in P], "s-", color=GRAY, ms=3.5, lw=1, label=r"$(\mathrm{Var}\,T_{Q_c}+\mathrm{Var}\,T_{Q_s})/\delta$")
bx.plot(l, [r["eps_lin"] for r in P], "^-", color=ORANGE, ms=3.5, lw=1, label=r"$\varepsilon$")
bx.plot(l, [r["delta"] for r in P], "o-", color=BLUE, ms=3.5, lw=1, label=r"$\delta$")
bx.set(xscale="log", yscale="log", xlabel=r"$L$", ylabel="energy"); bx.minorticks_off(); bx.set_xticks(range(4, 19, 2), [str(v) for v in range(4, 19, 2)]); bx.set_ylim(0.1, 6); bx.set_yticks([0.1, 0.2, 0.5, 1, 2, 5], ["0.1", "0.2", "0.5", "1", "2", "5"]); bx.legend(loc="upper right")
bx.text(0.03, 0.06, "(b)", transform=bx.transAxes)
fig.tight_layout(pad=0.3); fig.savefig("../fig_ed.pdf"); fig.savefig("fig_ed.png", dpi=200)
print("unique rings", len(U), "min delta", min(r["delta"] for r in U), "dmin/J", min(r["delta"]/r["Js"] for r in U), "T2/W range", y.min(), y.max(), "fig2b", [(r["L"], round(r["delta"], 4), round(r["eps_lin"], 4)) for r in P])

# ---- Table
C = json.load(open("results_cut.json")); G = json.load(open("results_general.json"))
ws, wc = {k: v[0] for k, v in R["worst"].items()}, {k: v[0] for k, v in C["worst"].items()}
gen = {}
for v in G.values():
    for k, c in v["checks"].items():
        gen[k] = max(gen.get(k, 0), c.get("ratio", c.get("resid")))
def sci(v):
    if v == 0: return "0"
    if v >= 0.01: return f"{v:.2f}" if v < 0.9995 else f"{v:.4f}"
    e = math.floor(math.log10(v)); return rf"${v/10**e:.1f}\times10^{{{e}}}$"
nu = lambda X: sum(r["unique"] for r in X["runs"]); ng = sum(v["stats"]["unique"] for v in G.values())
rows = [(rf"Rings, $S=\frac12$, $L\le18$ ({nu(R)} instances)", None),
        (r"Eqs.~(\ref{eq:X}), (\ref{eq:T}) (residual)", max(ws["f-sum identity for X_q"], ws["[H,Q_q] psi = -i T_q psi"])),
        (r"$\delta\le\varepsilon$", ws["delta <= X_c+X_s"]), (r"Eq.~(\ref{eq:XT})", ws["delta X_q <= |T_q psi|^2"]),
        (r"Lemma~\ref{lem:current}", ws["Var T_q <= (12 J^2/d^2 + 3J/2d) sum kappa^2"]),
        (r"Eq.~(\ref{eq:ringbound})", max(r["delta"] ** 4 / (144 * math.pi ** 2 * r["Js"] ** 2 / r["L"] * sum(d ** (2 - 2 * r["alpha"]) for d in range(1, r["L"] // 2 + 1))) for r in U)),
        (rf"Full space with cuts, $S=\frac12$, $L\le8$ ({nu(C)} instances)", None),
        (r"Lemma~\ref{lem:linear}", wc["|F psi|^2 <= (J/d) sum f^2 (mixed x/y field)"]),
        (r"Eq.~(\ref{eq:bond}), first bound", wc["bond: |<[T_A,[h,T_A]]>| <= |h|(|Fu|+|Fv|+|k|/2)^2"]),
        (r"Eq.~(\ref{eq:bond}), last bound", wc["bond, last form: <= 3|h|(|Fu|^2+|Fv|^2+k^2/4)"]),
        (r"Eq.~(\ref{eq:cutdc})", wc["<[T_A,[H,T_A]]> <= (6J^2/d + 3J/4) sum kA^2"]),
        (r"$2\delta\Var(T_A)\le\avg{[T_A,[H,T_A]]}$", wc["2 delta Var T_A <= <[T_A,[H,T_A]]>"]),
        (r"Eq.~(\ref{eq:cutavg})", wc["Var T <= 16 E_A Var T_A"]),
        (rf"General couplings, $S=\frac12,1,\frac32$, $L\le8$ ({ng} instances)", None),
        (r"Lemma~\ref{lem:linear}", gen["(a) linear field"]),
        (r"Lemma~\ref{lem:current}", max(gen["(b) variance, physical current"], gen["(b) variance, random kappa"])),
        (r"Eq.~(\ref{eq:main}), first inequality", max(gen["(d) d(1-|z|^2) <= X_c+X_s"], gen["random angles: d(1-z^2) <= eps"])),
        (r"Eq.~(\ref{eq:main}), second inequality", gen["random angles: eps <= K J^2 W/d^3"]),
        (r"$z_L=0$, invariant rings (residual)", gen["z = 0 (ring, half-odd-integer S)"])]
with open("../ed_table.tex", "w", newline="\n") as f:
    f.write("\\begin{table}[b]\n\\caption{Largest ratio of left to right side of each inequality (at most 1 if it holds), or largest residual of each identity, over all instances with a unique ground state.}\n\\label{tab:ed}\n\\begin{ruledtabular}\n\\begin{tabular}{lc}\nCheck & Worst value \\\\ \\hline\n")
    for n, v in rows:
        f.write(rf"\multicolumn{{2}}{{l}}{{\textit{{{n}}}}} \\" + "\n" if v is None else rf"\quad {n} & {sci(v)} \\" + "\n")
    f.write("\\end{tabular}\n\\end{ruledtabular}\n\\end{table}\n")
