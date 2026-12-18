# Sharp entropy tradeoffs for Burrows-Wheeler compression with a global order-zero coder

**Köksal Berkay Denktaş** · [ORCID 0009-0008-9261-1007](https://orcid.org/0009-0008-9261-1007)

[Manuscript PDF](paper/Denktas%20-%20Sharp%20entropy%20tradeoffs%20for%20Burrows-Wheeler%20compression%20with%20a%20global%20order-zero%20coder.pdf) · [LaTeX source](paper/paper.tex) · [CITATION.cff](CITATION.cff)

BW0 applies the unique-endmarker Burrows–Wheeler transform, removes the marker, applies move-to-front, and codes the ranks using a single global order-zero model. For alphabet size $h$ and multiplier $\mu>0$, the sharp linear additive allowance shared by every fixed context order is $\log_2\sum_{d=1}^h d^{-\mu}$ bits per input symbol. For binary inputs with zero linear allowance, the sharp factors are 2 at order zero, 4 at order one, and unbounded at each fixed order of at least two. This answers Conjecture 19 of [Kaplan, Landau, and Verbin](https://doi.org/10.1016/j.tcs.2007.07.020) for the specified global model.

[Zenodo preprint · DOI 10.5281/zenodo.25375559](https://doi.org/10.5281/zenodo.25375559)

## Verify

With Lean 4.36.0 and Python 3 installed, run the following from the repository root. The Lean file uses the toolchain's standard library, with no Mathlib dependency.

~~~sh
./check.sh
~~~

Set `LEAN=/path/to/lean` to use a standalone Lean binary. The script raises the shell stack limit where supported. For large kernel traces on a system whose default stack is too small, run on Linux with `ulimit -s 262144` before using the script.

- [BWTFinitary.lean](BWTFinitary.lean) checks the stable rank scan, single cycle, counts, exact integer inequalities, and general lemmas for stable-rank swaps and splicing cycle paths. [AXIOMS.txt](AXIOMS.txt) records the 12 audited declarations. The main asymptotic and analytic results are proved in the manuscript.
- [check.py](check.py) checks the finite witness, including inversion and re-sorting the rotations. [entropy_certificate.py](entropy_certificate.py) verifies the 196–197 bit gap with exact arithmetic.

Compile the PDF with `latexmk -pdf -cd paper/paper.tex` or by running `pdflatex paper.tex` from `paper/` until cross-references stabilize.

The manuscript and source package are licensed under [CC BY 4.0](LICENSE).
