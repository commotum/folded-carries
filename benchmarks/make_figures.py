#!/usr/bin/env python3
"""Generate pgfplots data tables and the V6 Welch scaling figure from verified JSON archives."""

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BENCH = ROOT / "benchmarks"
FIGDIR = ROOT / "paper" / "figures"
FIGDIR.mkdir(parents=True, exist_ok=True)


def _fmt_sci(val):
    s = f"{val:.2e}"
    mant, exp = s.split("e")
    return rf"{mant}\times10^{{{int(exp)}}}"


def _fmt_int_tex(val):
    return f"{val:,}".replace(",", "{,}")


def write_welch_tables():
    data = json.loads((BENCH / "welch_scaling.json").read_text())
    rows_a1 = [r for r in data["rows"] if r["a"] == 1]
    rows_a3 = [r for r in data["rows"] if r["a"] == 3]

    def dump_rows(path, rows):
        lines = [
            "n d genus field_size edges sup_edges setup_ms cold_ms fresh_p50_ms samp_p50_ms samp_p90_ms direct_ms"
        ]
        for r in rows:
            d_val = "nan" if r["direct_cpp_ms"] is None else f"{r['direct_cpp_ms']:.4f}"
            lines.append(
                f"{r['n']} {r['d']} {r['genus']} {r['field_size']} {r['live_edges']} "
                f"{r['support_live_edges']} {r['setup_ms']:.4f} {r['cold_total_ms']:.4f} "
                f"{r['fresh_query_p50_ms']:.4f} {r['sample_p50_ms']:.4f} "
                f"{r['sample_p90_ms']:.4f} {d_val}"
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
    return rows_a3[-1]


def write_welch_figure_tex(endpoint_row):
    cold_s = f"{endpoint_row['cold_total_ms'] / 1000.0:.2f}"
    fresh_ms = f"{round(endpoint_row['fresh_query_p50_ms'])}"
    samp_ms = f"{round(endpoint_row['sample_p50_ms'])}"
    field_sci = _fmt_sci(endpoint_row["field_size"])
    genus_sci = _fmt_sci(endpoint_row["genus"])
    edges_str = _fmt_int_tex(endpoint_row["live_edges"])
    sup_edges_str = _fmt_int_tex(endpoint_row["support_live_edges"])
    n_samples = endpoint_row.get("n_samples", 21)

    tex = (
        "% Figure 2: Extended Welch polynomial-regime scaling (n = 5..61) under one uniform uncached protocol.\n"
        "\\begin{tikzpicture}\n"
        "  \\pgfplotsset{\n"
        "    height=6.0cm, xmin=5, xmax=63, xtick={5,15,25,35,45,55,61},\n"
        "    grid=both, major grid style={black!12}, minor grid style={black!5},\n"
        "    legend pos=north west,\n"
        "    legend style={font=\\scriptsize,fill=white,fill opacity=0.94,\n"
        "                  draw=black!25,cells={anchor=west}},\n"
        "    label style={font=\\small}, tick label style={font=\\scriptsize},\n"
        "    title style={font=\\small\\bfseries,yshift=-2pt}\n"
        "  }\n"
        "  \\begin{semilogyaxis}[\n"
        "    name=leftplot, width=0.49\\textwidth, ymin=0.015, ymax=8e13,\n"
        "    xlabel={Qubits $n$}, ylabel={Wall-clock time (ms)},\n"
        "    title={(a) Welch timings ($a=3$, uniform uncached)}\n"
        "  ]\n"
        "    \\addplot[apscrimson,very thick,mark=square*,mark size=1.6pt]\n"
        "      table[x=n,y=direct_ms] {figures/welch_a3.dat};\n"
        "    \\addlegendentry{Direct C++17 (measured)}\n"
        "    \\addplot[apscrimson,thick,dashed,mark=none,forget plot]\n"
        "      table[x=n,y=direct_extrap_ms] {figures/welch_direct_extrap.dat}\n"
        "      node[pos=.68,sloped,below=2pt,inner sep=.5pt,\n"
        "           font=\\scriptsize,text=apscrimson] {Extrap.\\ $4\\times$ per $+2$ qubits};\n"
        "    \\addplot[apsnavy,very thick,mark=triangle*,mark size=1.8pt]\n"
        "      table[x=n,y=cold_ms] {figures/welch_a3.dat};\n"
        "    \\addlegendentry{Cold setup + first query}\n"
        "    \\addplot[apsgold,very thick,mark=*,mark size=1.5pt]\n"
        "      table[x=n,y=fresh_p50_ms] {figures/welch_a3.dat};\n"
        "    \\addlegendentry{Fresh signed query (p50)}\n"
        "    \\addplot[apsteal,thick,mark=diamond*,mark size=1.8pt]\n"
        "      table[x=n,y=samp_p50_ms] {figures/welch_a3.dat};\n"
        f"    \\addlegendentry{{Born sample (p50, {n_samples} draws)}}\n"
        "    \\draw[black!45,densely dotted] (axis cs:31,0.015) -- (axis cs:31,8e13);\n"
        "    \\node[anchor=south east,font=\\tiny,text=apsnavy]\n"
        f"      at (axis cs:61.5,1.5e4) {{${cold_s}\\text{{ s}}$}};\n"
        "    \\node[anchor=north east,font=\\tiny,align=right] at (axis cs:61.5,60)\n"
        f"      {{\\textcolor{{apsgold!80!black}}{{${fresh_ms}\\text{{ ms}}$ (fresh)}}\\\\[-1pt]\n"
        f"       \\textcolor{{apsteal}}{{${samp_ms}\\text{{ ms}}$ (Born)}}}};\n"
        "  \\end{semilogyaxis}\n"
        "  \\begin{semilogyaxis}[\n"
        "    at={(leftplot.outer north east)}, anchor=outer north west, xshift=0.45cm,\n"
        "    width=0.47\\textwidth, ymin=1, ymax=2e19,\n"
        "    xlabel={Qubits $n$}, ylabel={Count (log scale)},\n"
        "    title={(b) Measured live edges vs.\\ exponential genus}\n"
        "  ]\n"
        "    \\addplot[black!65,thick,dotted,mark=none]\n"
        "      table[x=n,y=field_size] {figures/welch_a3.dat};\n"
        "    \\addlegendentry{Field size $2^n$}\n"
        "    \\addplot[apscrimson,very thick,mark=square,mark size=1.5pt]\n"
        "      table[x=n,y=genus] {figures/welch_a3.dat};\n"
        "    \\addlegendentry{Curve genus $g=2^{(n-3)/2}+1$}\n"
        "    \\addplot[apsnavy,very thick,mark=*,mark size=1.5pt]\n"
        "      table[x=n,y=edges] {figures/welch_a3.dat};\n"
        "    \\addlegendentry{Signed edges ($J=h+2$)}\n"
        "    \\addplot[apsteal,thick,mark=diamond*,mark size=1.7pt]\n"
        "      table[x=n,y=sup_edges] {figures/welch_a3.dat};\n"
        "    \\addlegendentry{Support edges ($J=h+1$)}\n"
        "    \\node[anchor=east,font=\\tiny,text=black!75]\n"
        f"      at (axis cs:60.5,4.5e18) {{${field_sci}$}};\n"
        "    \\node[anchor=east,font=\\tiny,text=apscrimson]\n"
        f"      at (axis cs:60.5,2.2e9) {{${genus_sci}$}};\n"
        "    \\node[anchor=south east,font=\\tiny,text=apsnavy]\n"
        f"      at (axis cs:61.5,8e4) {{${edges_str}$}};\n"
        "    \\node[anchor=north east,font=\\tiny,text=apsteal]\n"
        f"      at (axis cs:61.5,3.2e3) {{${sup_edges_str}$}};\n"
        "  \\end{semilogyaxis}\n"
        "\\end{tikzpicture}\n"
    )
    (FIGDIR / "fig_welch_scaling.tex").write_text(tex)


def main():
    endpoint = write_welch_tables()
    write_welch_figure_tex(endpoint)
    print(f"Generated pgfplots tables and V6 Welch figure in {FIGDIR}")


if __name__ == "__main__":
    main()
