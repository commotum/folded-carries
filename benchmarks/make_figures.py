#!/usr/bin/env python3
"""Generate pgfplots data tables and vector figure TeX from verified JSON archives."""

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BENCH = ROOT / "benchmarks"
FIGDIR = ROOT / "paper" / "figures"
FIGDIR.mkdir(parents=True, exist_ok=True)


def write_welch_tables():
    data = json.loads((BENCH / "welch_scaling.json").read_text())
    rows_a1 = [r for r in data["rows"] if r["a"] == 1]
    rows_a3 = [r for r in data["rows"] if r["a"] == 3]

    def dump_rows(path, rows):
        lines = [
            "n d genus field_size edges sup_edges setup_ms query_ms tot_ms samp_p50_ms direct_ms"
        ]
        for r in rows:
            d_val = "nan" if r["direct_cpp_ms"] is None else f"{r['direct_cpp_ms']:.4f}"
            lines.append(
                f"{r['n']} {r['d']} {r['genus']} {r['field_size']} {r['live_edges']} "
                f"{r['support_live_edges']} {r['setup_ms']:.4f} {r['query_ms']:.4f} "
                f"{r['setup_plus_query_ms']:.4f} {r['sample_p50_ms']:.4f} {d_val}"
            )
        path.write_text("\n".join(lines) + "\n")

    dump_rows(FIGDIR / "welch_a1.dat", rows_a1)
    dump_rows(FIGDIR / "welch_a3.dat", rows_a3)

    # Exact 4x-per-+2 extrapolation of zero-RAM C++17 -O3 direct summation from n = 31
    r31 = [r for r in rows_a3 if r["n"] == 31][0]
    t31 = r31["direct_cpp_ms"]
    extrap_lines = ["n direct_extrap_ms"]
    for n in range(31, max(r["n"] for r in rows_a3) + 1, 2):
        factor = 4 ** ((n - 31) // 2)
        extrap_lines.append(f"{n} {t31 * factor:.4f}")
    (FIGDIR / "welch_direct_extrap.dat").write_text("\n".join(extrap_lines) + "\n")


def write_gl_table():
    data = json.loads((BENCH / "matched_summary.json").read_text())
    rows = sorted(data["gl_recovery_verified"], key=lambda r: (r["W"], r["n"]))
    lines = ["W n r ccz recovery_ms"]
    for r in rows:
        lines.append(f"{r['W']} {r['n']} {r['r']} {r['CCZ']} {r['recovery_s'] * 1000.0:.3f}")
    (FIGDIR / "gl_recovery.dat").write_text("\n".join(lines) + "\n")


def write_welch_figure_tex():
    tex = r"""% Figure 2: Extended Welch polynomial-regime scaling (n = 5..61) vs zero-RAM C++17 -O3 direct summation.
\begin{tikzpicture}
  % ---- Panel (a): Wall-clock time (ms) vs qubit count n ----
  \begin{semilogyaxis}[
    name=leftplot,
    width=0.49\textwidth,
    height=6.4cm,
    xlabel={Qubits $n$ (Welch exponent $d = 2^{(n-1)/2} + 3$)},
    ylabel={Wall-clock time (ms)},
    xmin=5, xmax=63,
    ymin=0.015, ymax=8e13,
    xtick={5,15,25,35,45,55,61},
    grid=both,
    major grid style={black!12},
    minor grid style={black!5},
    legend pos=north west,
    legend style={font=\scriptsize, fill=white, fill opacity=0.92, draw=black!25, cells={anchor=west}},
    label style={font=\small},
    tick label style={font=\scriptsize},
    title={\small\bfseries (a) Generic Welch ($a=3$) runtime scaling},
    title style={yshift=-2pt}
  ]
    % Measured direct C++17 -O3 (exact match through n = 31)
    \addplot[color=apscrimson, very thick, mark=square*, mark size=1.6pt]
      table[x=n, y=direct_ms] {figures/welch_a3.dat};
    \addlegendentry{Direct C++17 \texttt{-O3} (measured)}

    % 4x per +2 extrapolation past n = 31
    \addplot[color=apscrimson, thick, dashed, forget plot]
      table[x=n, y=direct_extrap_ms] {figures/welch_direct_extrap.dat};

    % Folded-carry setup + cold query
    \addplot[color=apsnavy, very thick, mark=triangle*, mark size=1.8pt]
      table[x=n, y=tot_ms] {figures/welch_a3.dat};
    \addlegendentry{Folded carry: setup + query}

    % Folded-carry exact signed query (2-term mod-4)
    \addplot[color=apsgold, very thick, mark=*, mark size=1.5pt]
      table[x=n, y=query_ms] {figures/welch_a3.dat};
    \addlegendentry{Folded carry: signed query}

    % Folded-carry zero-slack exact Born sample (median)
    \addplot[color=apsteal, thick, mark=diamond*, mark size=1.8pt]
      table[x=n, y=samp_p50_ms] {figures/welch_a3.dat};
    \addlegendentry{Zero-slack Born sample ($J{=}h{+}1$)}

    % Vertical marker at n = 31 (direct C++17 oracle ceiling)
    \draw[black!45, densely dotted, thick] (axis cs:31, 0.015) -- (axis cs:31, 8e13);
    \node[anchor=south west, font=\tiny, text=black!75, align=left] at (axis cs:31.5, 0.03)
      {$\leftarrow$ C++17 oracle\\[-1pt]\phantom{$\leftarrow$ }($n{\le}31$)};

    % Annotate n=61 gap
    \node[anchor=east, font=\tiny, text=apscrimson] at (axis cs:60.5, 2.2e13) {$\sim 244\text{ yr}$};
    \node[anchor=south east, font=\tiny, text=apsnavy] at (axis cs:61.5, 1.5e4) {$6.40\text{ s}$};
    \node[anchor=north east, font=\tiny, align=right] at (axis cs:61.5, 60)
      {\textcolor{apsgold!80!black}{$380\text{ ms}$ (signed)}\\[-1pt]\textcolor{apsteal}{$145\text{ ms}$ (Born)}};
  \end{semilogyaxis}

  % ---- Panel (b): Live carry edges (linear O(n)) vs exponential genus & field size ----
  \begin{semilogyaxis}[
    at={(leftplot.outer north east)},
    anchor=outer north west,
    xshift=0.45cm,
    width=0.47\textwidth,
    height=6.4cm,
    xlabel={Qubits $n$},
    ylabel={Count (log scale)},
    xmin=5, xmax=63,
    ymin=1, ymax=2e19,
    xtick={5,15,25,35,45,55,61},
    grid=both,
    major grid style={black!12},
    minor grid style={black!5},
    legend pos=north west,
    legend style={font=\scriptsize, fill=white, fill opacity=0.92, draw=black!25, cells={anchor=west}},
    label style={font=\small},
    tick label style={font=\scriptsize},
    title={\small\bfseries (b) Linear $O(n)$ edges vs.\ exponential genus},
    title style={yshift=-2pt}
  ]
    \addplot[color=black!65, thick, dotted, mark=none]
      table[x=n, y=field_size] {figures/welch_a3.dat};
    \addlegendentry{Field size $2^n$}

    \addplot[color=apscrimson, very thick, mark=square, mark size=1.5pt]
      table[x=n, y=genus] {figures/welch_a3.dat};
    \addlegendentry{Curve genus $g = 2^{(n-3)/2}+1$}

    \addplot[color=apsnavy, very thick, mark=*, mark size=1.5pt]
      table[x=n, y=edges] {figures/welch_a3.dat};
    \addlegendentry{Signed carry edges ($J{=}h{+}2$)}

    \addplot[color=apsteal, thick, mark=diamond*, mark size=1.7pt]
      table[x=n, y=sup_edges] {figures/welch_a3.dat};
    \addlegendentry{Zero-slack edges ($J{=}h{+}1$)}

    \node[anchor=east, font=\tiny, text=black!75] at (axis cs:60.5, 4.5e18) {$2.31\times 10^{18}$};
    \node[anchor=east, font=\tiny, text=apscrimson] at (axis cs:60.5, 2.2e9) {$5.37\times 10^{8}$};
    \node[anchor=south east, font=\tiny, text=apsnavy] at (axis cs:61.5, 8e4) {$44{,}380$};
    \node[anchor=north east, font=\tiny, text=apsteal] at (axis cs:61.5, 3.2e3) {$6{,}059$};
  \end{semilogyaxis}
\end{tikzpicture}
"""
    (FIGDIR / "fig_welch_scaling.tex").write_text(tex)


def write_gl_figure_tex():
    tex = r"""% Figure 3: Deterministic global GL(W, F_2) blind recovery scaling.
\begin{tikzpicture}
  \begin{semilogyaxis}[
    width=0.96\columnwidth,
    height=5.0cm,
    xlabel={Physical qubits $W = (2r+1)n$},
    ylabel={Blind $GL(W,\mathbb{F}_2)$ recovery (ms)},
    xmin=2, xmax=30,
    ymin=0.3, ymax=3500,
    xtick={3,6,9,12,15,20,25,28},
    grid=both,
    major grid style={black!12},
    minor grid style={black!5},
    label style={font=\small},
    tick label style={font=\scriptsize},
    legend pos=north west,
    legend style={font=\scriptsize, fill=white, fill opacity=0.92, draw=black!25, cells={anchor=west}},
  ]
    \addplot[color=apsnavy, very thick, mark=*, mark size=2pt]
      table[x=W, y=recovery_ms] {figures/gl_recovery.dat};
    \addlegendentry{Certified blind $\mathrm{GL}(W,\mathbb{F}_2)$ recovery}

    \node[anchor=north east, font=\tiny, text=apsnavy, align=right] at (axis cs:29.2, 65)
      {$W{=}28,\;1{,}642\;\mathrm{CCZ}$\\[-1pt]($430\text{ ms}$)};
    \node[anchor=north east, font=\tiny, text=black!70, align=right] at (axis cs:24.8, 12)
      {$W{=}25,\;1{,}166\;\mathrm{CCZ}$\\[-1pt]($209\text{ ms}$)};
  \end{semilogyaxis}
\end{tikzpicture}
"""
    (FIGDIR / "fig_gl_recovery.tex").write_text(tex)


def main():
    write_welch_tables()
    write_gl_table()
    write_welch_figure_tex()
    write_gl_figure_tex()
    print(f"Generated pgfplots tables and figures in {FIGDIR}")


if __name__ == "__main__":
    main()
