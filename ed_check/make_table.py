#!/usr/bin/env python3
"""Summarize the ED check JSON files into a LaTeX table and a Markdown report."""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
FILES = ["results_main.json", "results_random.json", "results_filter.json", "results_lr.json"]

# (check name in JSON, label in the LaTeX table)
ROWS = [
    ("<psi|U psi> = 0 (momentum shift by pi)", r"$|\langle\Psi|U\Psi\rangle|$ (residual)\footnote{Largest at a nearly degenerate size with $\delta\approx2\times10^{-8}$, within the accuracy $\|H\Psi-E_0\Psi\|/\delta$ of the computed eigenvector.}"),
    ("eps_lin direct = -(L/2) sum a_r k(r)", r"twist energy vs.\ Eq.~(\ref{eq:twist}) (residual)"),
    ("(3.3) delta <= eps_lin", r"$\delta/\varepsilon_{\rm lin}$, Eq.~(\ref{eq:twist})"),
    ("(3.3) eps_lin <= G L^{1-a} sum_{r!=0}|k|", r"Eq.~(\ref{eq:twistbound})"),
    ("(3.2) delta(|A psi|^2+|A^+ psi|^2) <= <[A^+,[H,A]]>", r"Eq.~(\ref{eq:dc}), first inequality"),
    ("(3.2) <[A^+,[H,A]]> <= (4/L) sum||h|| = 2J*", r"Eq.~(\ref{eq:dc}), second inequality"),
    ("(3.4) s_n <= 2J/delta", r"$s_n\le 2J/\delta$, Eq.~(\ref{eq:weights})"),
    ("(3.4) sum_r |k(r)|^2 <= J/delta", r"$\sum_r|k|^2\le J/\delta$"),
    ("(i) delta <= C(b/2)^{2/3} zeta^{1/3} L^{1-2a/3}", r"(i), Eq.~(\ref{eq:main})"),
    ("(iii) eta_i eta_j k(j-i) >= 0", r"(iii) sign alignment (violation)"),
    ("(iii) delta <= C sqrt(b zeta) L^{(1-a)/2}", r"(iii), Eq.~(\ref{eq:gauge})"),
    ("(iv) delta^2 <= L C zeta B_F", r"(iv), $\delta^2\le LJB_F$"),
    ("(ii) s_n - s_bn <= s_n e^{-b^2 delta^2}", r"(ii) filter error (violation)"),
    ("(ii) sum|k_b| <= (1/pi) int e^{-t^2/4b^2}(e^{vt}-1)dt/t", r"(ii) $\sum_r|k_b|$ bound"),
    ("(ii) sum|k-k_b| <= sqrt(LJ/delta) e^{-b^2 delta^2}", r"(ii) $\sum_r|k-k_b|$ bound"),
    ("(3.5) sum_j ||[X(t),Sx_j]|| <= (e^{vt}-1)/2", r"Lieb--Robinson sum, Eq.~(\ref{eq:LR})"),
    ("(3.5) m*(t) <= e^{vt}/2", r"$m_*(t)\le \mathrm{e}^{vt}/2$"),
]


def load():
    data = {}
    for f in FILES:
        p = os.path.join(HERE, f)
        if os.path.exists(p):
            with open(p, encoding="utf-8") as fh:
                data[f] = json.load(fh)
    return data


def worst_over(data):
    worst = {}
    for f, d in data.items():
        for name, w in d.get("worst", {}).items():
            if name not in worst or w["value"] > worst[name]["value"]:
                worst[name] = dict(w, file=f)
            if not w["ok"]:
                worst[name]["ok"] = False
    return worst


def counts(data):
    out = {}
    for f, d in data.items():
        out[f] = {"runs": d.get("n_runs"), "unique": d.get("n_unique_runs"), "failed": d.get("n_failed_runs")}
    return out


def fmt(x):
    if isinstance(x, str):
        return x
    if x == 0:
        return "0"
    if abs(x) < 1e-3:
        return f"{x:.1e}"
    return f"{x:.3f}"


def main():
    data = load()
    worst = worst_over(data)
    cnt = counts(data)
    main_unique = cnt.get("results_main.json", {}).get("unique")
    rand_unique = cnt.get("results_random.json", {}).get("unique")
    lines = [r"\begin{table}[t]",
             r"\caption{Exact-diagonalization test of the proof of Theorem~\ref{thm:main}. "
             r"For each inequality the largest ratio of left to right side over all tested sizes with a unique "
             r"ground state is shown (a value $\le1$ means the inequality holds everywhere); rows marked "
             r"``residual'' or ``violation'' show the largest deviation from an identity or sign statement. "
             + (f"Main sweep: {main_unique} unique sizes; random sweep: {rand_unique} unique sizes. " if main_unique else "")
             + r"}",
             r"\label{tab:ed}",
             r"\begin{ruledtabular}",
             r"\begin{tabular}{lc}",
             r"Check & worst value \\ \hline"]
    md = ["# ED check of Theorem T3.1: summary", "",
          "Ratios are lhs/rhs (must be <= 1); residual/violation rows must vanish.", "",
          "| check | worst value | OK | where |", "|---|---|---|---|"]
    all_ok = True
    for key, label in ROWS:
        w = worst.get(key)
        if w is None:
            continue
        lines.append(f"{label} & {fmt(w['value'])} \\\\")
        md.append(f"| `{key}` | {fmt(w['value'])} | {'yes' if w['ok'] else '**NO**'} | {w['where']} ({w['file']}) |")
        all_ok &= w["ok"]
    for key, w in sorted(worst.items()):
        all_ok &= w["ok"]
    lines += [r"\end{tabular}", r"\end{ruledtabular}", r"\end{table}"]
    md += ["", "## Run counts", ""]
    for f, c in cnt.items():
        md.append(f"- {f}: runs={c['runs']}, unique-ground-state runs={c['unique']}, runs with a failed check={c['failed']}")
    md += ["", f"**All checks passed: {all_ok}**", "", "## All checks (worst values)", "",
           "| check | type | worst | OK | where |", "|---|---|---|---|---|"]
    for key, w in sorted(worst.items()):
        md.append(f"| `{key}` | {w['type']} | {fmt(w['value'])} | {'yes' if w['ok'] else '**NO**'} | {w['where']} |")
    bfp = os.path.join(HERE, "results_bf.json")
    if os.path.exists(bfp):
        with open(bfp, encoding="utf-8") as fh:
            bf = json.load(fh)
        md += ["", "## Part (iv): monotone one-sign tails (no ED)", "",
               "| alpha | L | B_F | L*B_F | explicit bound on B_F |", "|---|---|---|---|---|"]
        for run in bf["runs"]:
            for row in run["rows"]:
                md.append(f"| {run['alpha']} | {row['L']} | {row['BF']:.3e} | {row['L*BF']:.3e} | {row['bound']:.3e} |")
            md.append(f"| {run['alpha']} | bounds hold: {run['all_ok']} | L*B_F decreasing: {run['L*BF_decreasing']} | | |")
    with open(os.path.join(HERE, "ed_table.tex"), "w", encoding="utf-8") as fh:
        fh.write("\n".join(lines) + "\n")
    with open(os.path.join(HERE, "SUMMARY.md"), "w", encoding="utf-8") as fh:
        fh.write("\n".join(md) + "\n")
    print("\n".join(md))
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
