# Scope and prior work

Research note dated 26 December 2026. **Iulian Robert Andrei**, independent researcher, Bucharest, Romania. OpenAI Codex assisted as a tool.

## Precisely which question is addressed?

The [first Hexagon version of Santiago Pineda Montoya's *Spectral gaps and powerful neighbours*, end of §9, p. 45](https://hexagonmath.org/pdf/2612.06748v1#page=45), asks for a simultaneous optimization. The last sentence before §10 is

> An open optimization problem is to attain simultaneously the small unit cutoff here and the smaller gap exponent of justin.

The target is the uniform binary constant 81 and the exponent $46/\rho$ of the first row in [justin, Theorem 1](https://hexagonmath.org/pdf/2612.02830v1#page=1). Both conditions hold in the conditional estimate proved here.

## References and limits

* [J] justin, *Explicit gaps between cube-full and powerful integers*, [Hexagon 2612.02830v1](https://hexagonmath.org/pdf/2612.02830v1), 16 December 2026, Proposition 4, §§3–7 and Appendix A. We use its two-interval profile A, its local rules and its exact exponent identity. The letter B below denotes Pineda Montoya's profile, distinct from justin's profile B.
* [P] Santiago Pineda Montoya, *Spectral gaps and powerful neighbours*, [Hexagon 2612.06748v1](https://hexagonmath.org/pdf/2612.06748v1), 23 December 2026, §§5.5–5.10 and 9. We use the interpolation rules for a prescribed reading order and the exact contacts at two. See also the [source revision](https://github.com/sapinedamo/weak-campana-sums/blob/d50f65215f30efbd4eb956d07caa806623401999/paper/series/III_Gaps.tex#L136-L142) distinguishing the relative hypothesis from its unit restriction and the separate enumeration. The wording of the optimization question above is from the cited Hexagon version.
* [O] OpenAI, [*Absolute spectral height inequalities on the projective line*](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026), 14 December 2026, Theorem 10.2 and Lemma 10.3. We assume their specialization with the frame, coefficient, shift and pivot rules for the two profiles and range specified in [Proof.md](Proof.md). The [formalization scope](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md) is relevant when interpreting the status.
* [Erdős #366](https://www.erdosproblems.com/366) asks about unit distance in a particular order. This conditional optimization does not establish a new unit classification.

The literature search included the two first-version papers, the later public source of [P], and searches for further estimates involving the degree-48 cover, explicit gaps, the two constants and Hall's inequality. No independently checked claim of priority is made. The numerical interval implementation and the three Lean files were written for this note.

## Record

Local checks on 26 December 2026 are in [verification/Arithmetic.txt](verification/Arithmetic.txt) and [verification/Lean.txt](verification/Lean.txt).

A further search on 26 December 2026 compared the Hexagon entries for [2612.02830](https://hexagonmath.org/2612.02830v1) and [2612.06748](https://hexagonmath.org/2612.06748v1) and [Pineda Montoya’s public LaTeX source](https://github.com/sapinedamo/weak-campana-sums/blob/d50f65215f30efbd4eb956d07caa806623401999/paper/series/III_Gaps.tex) against searches for the simultaneous cutoff, the smaller gap exponent and the numerical value 31.701042347. No earlier treatment of the same result was identified in the material checked. Search coverage is incomplete.

## Public record

The initial public version is dated 26 December 2026. See the [commit history](https://github.com/IulianRobert94/simultaneous-powerful-gaps/commits/main/) for the timestamp and [GitHub Actions](https://github.com/IulianRobert94/simultaneous-powerful-gaps/actions) for the status of the public verification. A public timestamp establishes availability of this version. Worldwide priority requires separate bibliographic evidence.
