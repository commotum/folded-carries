#!/usr/bin/env python3
"""Generate pgfplots data tables and the V5 Welch scaling figure from verified JSON archives."""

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


def write_welch_figure_tex():
    tex = r"""% Figure 2: Extended Welch polynomial-regime scaling (n = 5..61) vs zero-RAM C++17 -O3 direct summation.
\begin{tikzpicture}
  \pgfplotsset{
    height=6.0cm, xmin=5, xmax=63, xtick={5,15,25,35,45,55,61},
    grid=both, major grid style={black!12}, minor grid style={black!5},
    legend pos=north west,
    legend style={font=\scriptsize,fill=white,fill opacity=0.94,
                  draw=black!25,cells={anchor=west}},
    label style={font=\small}, tick label style={font=\scriptsize},
    title style={font=\small\bfseries,yshift=-2pt}
  }
  \begin{semilogyaxis}[
    name=leftplot, width=0.49\textwidth, ymin=0.015, ymax=8e13,
    xlabel={Qubits $n$}, ylabel={Wall-clock time (ms)},
    title={(a) Welch timings ($a=3$)}
  ]
    \addplot[apscrimson,very thick,mark=square*,mark size=1.6pt]
      table[x=n,y=direct_ms] {figures/welch_a3.dat};
    \addlegendentry{Direct C++17 (measured)}
    \addplot[apscrimson,thick,dashed,mark=none,forget plot]
      table[x=n,y=direct_extrap_ms] {figures/welch_direct_extrap.dat}
      node[pos=.64,sloped,above=1pt,inner sep=.5pt,
           font=\scriptsize,text=apscrimson] {Extrap.\ $4\times$ per $+2$ qubits};
    \addplot[apsnavy,very thick,mark=triangle*,mark size=1.8pt]
      table[x=n,y=tot_ms] {figures/welch_a3.dat};
    \addlegendentry{Signed setup + query}
    \addplot[apsgold,very thick,mark=*,mark size=1.5pt]
      table[x=n,y=query_ms] {figures/welch_a3.dat};
    \addlegendentry{Signed query}
    \addplot[apsteal,thick,mark=diamond*,mark size=1.8pt]
      table[x=n,y=samp_p50_ms] {figures/welch_a3.dat};
    \addlegendentry{Born sample (median)}
    \draw[black!45,densely dotted] (axis cs:31,0.015) -- (axis cs:31,8e13);
    \node[anchor=south east,font=\tiny,text=apsnavy]
      at (axis cs:61.5,1.5e4) {$6.40\text{ s}$};
    \node[anchor=north east,font=\tiny,align=right] at (axis cs:61.5,60)
      {\textcolor{apsgold!80!black}{$380\text{ ms}$ (signed)}\\[-1pt]
       \textcolor{apsteal}{$145\text{ ms}$ (Born)}};
  \end{semilogyaxis}
  \begin{semilogyaxis}[
    at={(leftplot.outer north east)}, anchor=outer north west, xshift=0.45cm,
    width=0.47\textwidth, ymin=1, ymax=2e19,
    xlabel={Qubits $n$}, ylabel={Count (log scale)},
    title={(b) Measured live edges vs.\ exponential genus}
  ]
    \addplot[black!65,thick,dotted,mark=none]
      table[x=n,y=field_size] {figures/welch_a3.dat};
    \addlegendentry{Field size $2^n$}
    \addplot[apscrimson,very thick,mark=square,mark size=1.5pt]
      table[x=n,y=genus] {figures/welch_a3.dat};
    \addlegendentry{Curve genus $g=2^{(n-3)/2}+1$}
    \addplot[apsnavy,very thick,mark=*,mark size=1.5pt]
      table[x=n,y=edges] {figures/welch_a3.dat};
    \addlegendentry{Signed edges ($J=h+2$)}
    \addplot[apsteal,thick,mark=diamond*,mark size=1.7pt]
      table[x=n,y=sup_edges] {figures/welch_a3.dat};
    \addlegendentry{Support edges ($J=h+1$)}
    \node[anchor=east,font=\tiny,text=black!75]
      at (axis cs:60.5,4.5e18) {$2.31\times10^{18}$};
    \node[anchor=east,font=\tiny,text=apscrimson]
      at (axis cs:60.5,2.2e9) {$5.37\times10^8$};
    \node[anchor=south east,font=\tiny,text=apsnavy]
      at (axis cs:61.5,8e4) {$44{,}380$};
    \node[anchor=north east,font=\tiny,text=apsteal]
      at (axis cs:61.5,3.2e3) {$6{,}059$};
  \end{semilogyaxis}
\end{tikzpicture}
"""
    (FIGDIR / "fig_welch_scaling.tex").write_text(tex)


def main():
    write_welch_tables()
    write_welch_figure_tex()
    print(f"Generated pgfplots tables and V5 Welch figure in {FIGDIR}")


if __name__ == "__main__":
    main()
