# A simultaneous constant and exponent for gaps between cube-full and powerful integers

[Research paper](paper/profile.pdf) · [LaTeX source](paper/profile.tex) · [Prior work](PRIORITY.md)

**Iulian Robert Andrei** · Independent researcher, Bucharest, Romania · [GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com)

Research note, 26 December 2026. OpenAI Codex assisted as a research, proof and writing tool.

**Conditional result.** We address the optimization question at the end of §9 of [Santiago Pineda Montoya, *Spectral gaps and powerful neighbours*, p. 45](https://hexagonmath.org/pdf/2612.06748v1#page=45). Can one keep his unit cutoff and simultaneously obtain the smaller variable-gap exponent of [justin, Theorem 1](https://hexagonmath.org/pdf/2612.02830v1)?

Let $U,V$ be distinct positive integers, with every prime in $U$ occurring at least three times and every prime in $V$ occurring at least twice. Write $K=|U-V|$, $X=\max(U,V)$, $g=\gcd(U,V)$ and

$$
 \rho=3-\sqrt{40-72\sqrt{3/11}},\qquad \beta=46/\rho=31.701042347\ldots .
$$

Assume the degree-48 independent-orders comparisons, coefficient and local rules for the two specified profiles in [the proof](Proof.md). Then

$$
 X<2^{b(K)}\max\{K,g\,\operatorname{rad}(K)^\beta\}\le 2^{b(K)}K^\beta,
 \qquad b(1)=81,\quad b(K)=80.6\quad(K\ge2).
$$

Neither order of the endpoints is excluded. No coprimality is assumed. The proof also gives a [weighted version](Proof.md#5-prime-by-prime-weights) when no prime power of exponent thirteen divides the reduced gap $K/g$.

| Conditional bound on $X$ | Binary constant | Exponent on $K$ |
|---|---:|---:|
| justin, first profile | 88 | $\beta$ |
| justin, second profile | 84 | $32.11237\ldots$ |
| Pineda Montoya | 81 | $32.12$ |
| This argument | 81 at one, 80.6 above one | $\beta$ |

The key is to retain dependence of the archimedean error on the ratio $X/K$. If the proposed bound fails, the ratio usually grows rapidly with the radical of the gap. A prime with high multiplicity in the reduced gap supplies a different saving. This lets two comparisons cover different ranges.

## What was checked

* [The proof](Proof.md) derives the logarithmic comparisons using the stated external hypotheses and two earlier papers. It identifies exactly where those hypotheses enter.
* [check.py](check.py) uses only rational arithmetic. It checks all 600 dyadic bins, both profile constants, integration bounds and all 12 threshold comparisons. [Recorded output](verification/Arithmetic.txt).
* Lean 4.36 with Mathlib checks the combination of the comparisons, the exponent bounds and the arithmetic reduction for the full statements. [Recorded output](verification/Lean.txt). The premise `Simultaneous.Spectral` contains the twelve logarithmic comparisons and is an explicit hypothesis. No spectral theorem is added as an axiom. The Python arithmetic and the deduction of these comparisons from the spectral framework are outside the Lean proof.

**The unit estimate is not a classification of [Erdős #366](https://www.erdosproblems.com/366).** Excluding the entire remaining finite range would additionally require a verified classification. The general spectral input is itself an external hypothesis. No exhaustive search is used here.

## Reproduction

~~~bash
python3 -B check.py
lake build
lake env lean verification/Audit.lean
~~~

The pinned project passed a Lake build with warnings treated as errors, a separate Lean audit and the rational checks. See [prior work and provenance](PRIORITY.md).

[GitHub Actions](https://github.com/IulianRobert94/simultaneous-powerful-gaps/actions) · [Software Heritage origin](https://archive.softwareheritage.org/browse/origin/?origin_url=https://github.com/IulianRobert94/simultaneous-powerful-gaps) · [Bibliographic record](PRIORITY.md)
