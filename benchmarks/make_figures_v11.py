#!/usr/bin/env python3
"""Generate pgfplots data tables and the V11 Welch benchmark figures from welch_v11.json."""

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BENCH = ROOT / "benchmarks"
FIGDIR = ROOT / "paper" / "figures"
FIGDIR.mkdir(parents=True, exist_ok=True)


def write_v11_tables():
    data = json.loads((BENCH / "welch_v11.json").read_text())

    # 1. Matched EPYC 7F72 direct vs Gen-4 series (n = 11..51)
    direct_lines = ["n direct_s folded_cold_s folded_warm_s"]
    for row in data["direct_comparison"]:
        n = row["n"]
        d_s = row["direct_epyc_7f72"]["total_s"]
        g4 = row["gen4_epyc_7f72_control"]
        direct_lines.append(
            f"{n} {d_s:.9g} {g4['first_call_s']:.9g} {g4['warm_signed_p50_s']:.9g}"
        )
    (FIGDIR / "welch_v11_direct.dat").write_text("\n".join(direct_lines) + "\n")

    # 2. Primary unified scaling series (cn-x-1, AMD EPYC 9755, job 22252434)
    buckets = {
        (1, "t2"): [],
        (1, "hi"): [],
        (16, "t2"): [],
        (16, "hi"): [],
        (64, "t2"): [],
        (64, "hi"): [],
    }
    for row in data["scaling"]:
        th = row["threads"]
        kind = "t2" if row["period_t"] == 2 else "hi"
        s = row.get("signed_p50_s", row.get("signed_s"))
        b = row.get("born_p50_s", row.get("born_s"))
        buckets[(th, kind)].append((row["n"], s, b, row["period_t"]))

    for (th, kind), rows in buckets.items():
        rows.sort(key=lambda r: r[0])
        lines = ["n signed_s born_s period_t"]
        for n, s, b, t in rows:
            lines.append(f"{n} {s:.9g} {b:.9g} {t}")
        (FIGDIR / f"welch_v11_{kind}_{th}t.dat").write_text("\n".join(lines) + "\n")

    return data


def write_crossover_figure_tex():
    tex = r"""% Figure 2: Matched single-core AMD EPYC 7F72 direct-summation crossover (n = 11..51).
\begin{tikzpicture}
  \begin{semilogyaxis}[
    width=\columnwidth,
    height=5.8cm,
    xmin=10, xmax=53.8,
    xtick={11,19,27,35,43,51},
    ymin=1e-5, ymax=2.5e6,
    ytick={1e-5,1e-3,1e-1,1e1,1e3,1e5},
    grid=both,
    major grid style={black!12},
    minor grid style={black!5},
    label style={font=\small},
    tick label style={font=\scriptsize},
    legend pos=north west,
    legend style={
      font=\scriptsize,
      fill=white,
      fill opacity=0.94,
      draw=black!25,
      inner sep=2.5pt,
      cells={anchor=west}
    },
    xlabel={Qubits $n$},
    ylabel={Wall-clock time (s)}
  ]
    \draw[black!40,densely dotted] (axis cs:29,1e-5) -- (axis cs:29,2.5e6);
    \draw[black!40,densely dotted] (axis cs:33,1e-5) -- (axis cs:33,2.5e6);
    \node[anchor=south east,font=\tiny,text=black!70,inner sep=1.5pt]
      at (axis cs:28.6,1.6e-5) {Warm: $29$};
    \node[anchor=south west,font=\tiny,text=black!70,inner sep=1.5pt]
      at (axis cs:33.4,1.6e-5) {Cold: $33$};

    \addplot[apscrimson,very thick,mark=square*,mark size=1.5pt]
      table[x=n,y=direct_s] {figures/welch_v11_direct.dat};
    \addlegendentry{Direct sum ($2^n$ terms)}
    \addplot[apsnavy,very thick,mark=triangle*,mark size=1.75pt]
      table[x=n,y=folded_cold_s] {figures/welch_v11_direct.dat};
    \addlegendentry{Folded first call (incl.\ setup)}
    \addplot[apsteal,very thick,mark=diamond*,mark size=1.75pt]
      table[x=n,y=folded_warm_s] {figures/welch_v11_direct.dat};
    \addlegendentry{Folded warm (p50, 5 labels)}

    % Offset speedup bracket at n = 51 so it never crosses the cold-call marker
    \draw[thin,black!55] (axis cs:51.5,149454.28) -- (axis cs:52.4,149454.28);
    \draw[thin,black!55] (axis cs:51.5,0.00989) -- (axis cs:52.4,0.00989);
    \draw[<->,>=stealth,thin,black!65] (axis cs:52.1,0.00989) -- (axis cs:52.1,149454.28);
    \node[anchor=east,font=\scriptsize,text=black!80,fill=white,fill opacity=0.9,text opacity=1,inner sep=1.5pt]
      at (axis cs:51.5,40) {$1.5{\times}10^7{\times}$};

    \node[anchor=east,font=\scriptsize,text=apscrimson,inner sep=1.5pt]
      at (axis cs:49.3,2.2e5) {$41.5\text{ h}$};
    \node[anchor=south east,font=\scriptsize,text=apsnavy,inner sep=1.5pt]
      at (axis cs:50.2,0.45) {$0.19\text{ s}$};
    \node[anchor=north east,font=\scriptsize,text=apsteal,inner sep=1.5pt]
      at (axis cs:50.2,0.0048) {$9.9\text{ ms}$};
  \end{semilogyaxis}
\end{tikzpicture}
"""
    (FIGDIR / "fig_welch_crossover.tex").write_text(tex)


def write_scaling_figure_tex():
    tex = r"""% Figure 3: Spacious two-panel Welch scaling on cn-x-1 (AMD EPYC 9755, job 22252434, n = 11..10,000,001).
{\centering\ref{welchscalinglegend}\par\vspace{5pt}}
\begin{tikzpicture}
  \pgfplotsset{
    height=6.1cm,
    xmin=6, xmax=4.5e7,
    xtick={10,100,1000,10000,100000,1000000,10000000},
    ymin=6e-5, ymax=6e3,
    ytick={1e-4,1e-2,1e0,1e2},
    grid=both,
    major grid style={black!12},
    minor grid style={black!5},
    label style={font=\small},
    tick label style={font=\scriptsize},
    title style={font=\small\bfseries,yshift=-2pt}
  }

  % Panel (a): Exact signed amplitude evaluation
  \begin{loglogaxis}[
    name=leftplot,
    width=0.49\textwidth,
    xlabel={Qubits $n$},
    ylabel={Wall-clock time (s)},
    title={(a) Exact signed amplitude evaluation},
    legend to name=welchscalinglegend,
    legend columns=4,
    legend style={
      font=\scriptsize,
      fill=white,
      draw=black!25,
      inner sep=3pt,
      column sep=8pt,
      /tikz/every even column/.append style={column sep=8pt}
    }
  ]
    \addplot[black!35,thick,densely dashed,mark=none,forget plot,domain=100:1.5e7,samples=2]
      {1.2e-6*x}
      node[pos=0.55,sloped,below=1.5pt,font=\scriptsize,text=black!60] {$\propto n$};

    \addplot[apsnavy,very thick,mark=*,mark size=1.7pt]
      table[x=n,y=signed_s] {figures/welch_v11_t2_1t.dat};
    \addlegendentry{1 thread ($t=2$)}
    \addplot[apsnavy,thick,mark=*,only marks,mark size=2.1pt,mark options={fill=white},forget plot]
      table[x=n,y=signed_s] {figures/welch_v11_hi_1t.dat};

    \addplot[apsteal,very thick,mark=triangle*,mark size=2.0pt]
      table[x=n,y=signed_s] {figures/welch_v11_t2_16t.dat};
    \addlegendentry{16 threads ($t=2$)}
    \addplot[apsteal,thick,mark=triangle*,only marks,mark size=2.3pt,mark options={fill=white},forget plot]
      table[x=n,y=signed_s] {figures/welch_v11_hi_16t.dat};

    \addplot[apscrimson,very thick,mark=square*,mark size=1.6pt]
      table[x=n,y=signed_s] {figures/welch_v11_t2_64t.dat};
    \addlegendentry{64 threads ($t=2$)}
    \addplot[apscrimson,thick,mark=square*,only marks,mark size=1.9pt,mark options={fill=white},forget plot]
      table[x=n,y=signed_s] {figures/welch_v11_hi_64t.dat};

    \addlegendimage{only marks,mark=*,mark size=1.9pt,draw=black!75,fill=white}
    \addlegendentry{Higher period ($t=6,36$)}

    \node[anchor=south,font=\scriptsize,text=apsnavy,inner sep=1.5pt]
      at (axis cs:10001,200) {$t=36$};
    \node[anchor=east,font=\scriptsize,text=apscrimson,inner sep=2pt]
      at (axis cs:6.0e6,1550) {$23.5\text{ min}$};
    \node[anchor=north west,font=\scriptsize,text=apscrimson,inner sep=1.5pt]
      at (axis cs:1.1e6,36) {$49.2\text{ s}$};
  \end{loglogaxis}

  % Panel (b): Exact Born sampling
  \begin{loglogaxis}[
    at={(leftplot.outer north east)}, anchor=outer north west, xshift=0.45cm,
    width=0.47\textwidth,
    xlabel={Qubits $n$},
    title={(b) Exact Born sampling}
  ]
    \addplot[black!35,thick,densely dashed,mark=none,forget plot,domain=400:1.5e7,samples=2]
      {2.2e-7*x}
      node[pos=0.52,sloped,below=1.5pt,font=\scriptsize,text=black!60] {$\propto n$};

    \addplot[apsnavy,very thick,mark=*,mark size=1.7pt]
      table[x=n,y=born_s] {figures/welch_v11_t2_1t.dat};
    \addplot[apsnavy,thick,mark=*,only marks,mark size=2.1pt,mark options={fill=white}]
      table[x=n,y=born_s] {figures/welch_v11_hi_1t.dat};

    \addplot[apsteal,very thick,mark=triangle*,mark size=2.0pt]
      table[x=n,y=born_s] {figures/welch_v11_t2_16t.dat};
    \addplot[apsteal,thick,mark=triangle*,only marks,mark size=2.3pt,mark options={fill=white}]
      table[x=n,y=born_s] {figures/welch_v11_hi_16t.dat};

    \addplot[apscrimson,very thick,mark=square*,mark size=1.6pt]
      table[x=n,y=born_s] {figures/welch_v11_t2_64t.dat};
    \addplot[apscrimson,thick,mark=square*,only marks,mark size=1.9pt,mark options={fill=white}]
      table[x=n,y=born_s] {figures/welch_v11_hi_64t.dat};

    \node[anchor=south,font=\scriptsize,text=apsnavy,inner sep=1.5pt]
      at (axis cs:10001,50) {$t=36$};
    \node[anchor=south,font=\scriptsize,text=apscrimson,align=center,inner sep=1.5pt]
      at (axis cs:8.0e6,250) {$2.5\text{ min}$\\[-1.5pt](1 prop.)};
    \node[anchor=north west,font=\scriptsize,text=apscrimson,align=left,inner sep=1.5pt]
      at (axis cs:1.1e6,19) {$27.6\text{ s}$\\[-1.5pt](3 prop.)};
  \end{loglogaxis}
\end{tikzpicture}
"""
    (FIGDIR / "fig_welch_scaling_v11.tex").write_text(tex)


def main():
    write_v11_tables()
    write_crossover_figure_tex()
    write_scaling_figure_tex()
    print(f"Generated V11 pgfplots tables, fig_welch_crossover.tex, and fig_welch_scaling_v11.tex in {FIGDIR}")


if __name__ == "__main__":
    main()
