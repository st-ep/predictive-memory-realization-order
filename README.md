# Predictive Memory in Nonlinear Dynamical Systems

**Stepan Tretiakov** · Preprint · 17 December 2026

[Read the paper (24 pages)](predictive_memory.pdf) · [Download the LaTeX source](arxiv_source.zip)

Suppose an observer who knows the entire input history can send a continuous message of $k$ real numbers that works for every future input. How many state coordinates does a simulator need if it must update its predictions as the input arrives?

To build the paper, extract the source archive and run `latexmk -pdf main.tex` in the extracted directory.

The [Lean 4 development](lean/README.md) verifies earlier population results, including the eight-state cubic example. The general theorem and the alternating-clock construction in Appendix D remain outside the scope of that formalization.

The previous preprint, *A Cubic Memory Law for Dynamical Systems*, is available as a [PDF](https://github.com/st-ep/predictive-memory-realization-order/blob/d74f3d38958661b309c769278f3d98e5be172614/predictive_memory.pdf) and a [source archive](https://github.com/st-ep/predictive-memory-realization-order/blob/d74f3d38958661b309c769278f3d98e5be172614/arxiv_source.zip).
