# Predictive Memory in Nonlinear Dynamical Systems

**Stepan Tretiakov** · Preprint · 12 December 2026

An observer who knows the entire input history can summarize it in a continuous message of $k$ real numbers that works for every future input. How many state coordinates does a simulator need if it must update its predictions as the input arrives?

| Document | PDF | LaTeX |
| --- | --- | --- |
| Main paper | [38 pages](predictive_memory.pdf) | [Source archive](arxiv_source.zip) |
| Supplement on populations of fixed local dimension | [5 pages](fixed_dimension_supplement.pdf) | [Source archive](supplement_source.zip) |

To build either document, extract its archive into a separate directory and run `latexmk -pdf main.tex` there.

The [Lean 4 development](lean/README.md) verifies earlier population results, including the eight-state cubic example. The general theorem and the six-state construction in this preprint have written proofs and remain outside the scope of that formalization.

The previous preprint, *A Cubic Memory Law for Dynamical Systems*, is available as a [PDF](https://github.com/st-ep/predictive-memory-realization-order/blob/d74f3d38958661b309c769278f3d98e5be172614/predictive_memory.pdf) and a [source archive](https://github.com/st-ep/predictive-memory-realization-order/blob/d74f3d38958661b309c769278f3d98e5be172614/arxiv_source.zip).
