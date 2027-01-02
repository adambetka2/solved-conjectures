# Spin estimates and time blocks

[Yang–Mills](../../README.md) · [YMSpin](YMSpin/) · [QuantitativeRFLean](QuantitativeRFLean/) · [Bending](../MassGap/Bending/)

The estimates below retain their respective spectral, interaction and comparison hypotheses. They do not establish a positive continuum mass.

| Input | Conclusion |
|---|---|
| [Decay](QuantitativeRFLean/Decay.lean) | [TimeBlocks](TimeBlocks.lean) bounds the spectral edge from a distant correlation estimate with a subexponential prefactor. |
| [Stress](YMSpin/Stress.lean) | [StressShape](StressShape.lean) expresses the shear profile in Hankel form and tests its finite samples. |
| [Bending](YMSpin/Bending.lean) | [ShortScale](ShortScale.lean) identifies the response curve and proves uniqueness for the mixture equation. |
| [Response](YMSpin/Response.lean) | [ResponsePrice](ResponsePrice.lean) compares resolvent measurements with the quadratic form and spectral edge. |
| [Plaquette](YMSpin/Plaquette.lean) | [Three](Three.lean) bounds the three-colour channel costs. [Orders3](Orders3.lean) controls the expansion through order ten and bounds its tail. |

Run `sh scripts/verify.sh joint` at the repository root. The [verifier](../../../scripts/verify_joint.py) checks the [source hashes](../../pins/bending/joint/pins.json), compiles the two libraries in separate directories because they share module names, and checks all 42 theorem roots for axioms outside `propext`, `Classical.choice` and `Quot.sound`. Add `--replay` for kernel replay.

The local inputs preserve the declarations of the December 2026 YMSpin and QuantitativeRFLean sources. The manifest records both the original hashes and the hashes after removing comments and normalizing whitespace.
