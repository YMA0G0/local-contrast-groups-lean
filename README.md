# Local Contrast Transformation Groups in Lean 4

Machine-checked Lean 4 + Mathlib4 formalization of local affine and local monotone-bijection contrast transformation groups acting on real-valued images, including regularity subgroups and explicit counterexamples.

## Abstract

Imaging pipelines frequently invoke "local contrast invariance" or "local contrast equivariance" informally. This repository formalizes pointwise positive affine transformations (`LocalAffine X`) and pointwise order isomorphisms (`LocalNonlinear X := X → (ℝ ≃o ℝ)`) in Lean 4 (`v4.38.0-rc2`) using Mathlib4, proves their group structures and image actions (`MulAction`), characterizes which regularity and support restrictions preserve group closure, and constructs explicit counterexamples showing where group axioms or identifiability fail.

## Mathematical Motivation

Spatial geometric transformations (e.g., rotations or diffeomorphisms) act on pixel coordinates via `Equiv.Perm X`. In contrast, local illumination and contrast changes act *fiberwise* on pixel intensities `X → ℝ`. Establishing which contrast families actually form groups—and how they interact with spatial coordinate warps—provides a precise algebraic foundation before designing or evaluating contrast-equivariant neural architectures.

## Formal Definitions

- **`LocalAffine X`** (`LocalAffine/Definitions.lean`): Pairs `(scale : X → ℝ, bias : X → ℝ)` with `scale_pos : ∀ x, 0 < scale x`, acting pointwise by `(g • I) x = g.scale x * I x + g.bias x`.
- **`ContrastOrderIso` & `LocalNonlinear X`** (`LocalNonlinear/Definitions.lean`): `ℝ ≃o ℝ` (strictly monotone bijections of `ℝ`) and pointwise functions `X → (ℝ ≃o ℝ)`.
- **`ContrastRep.geomAct` & `FeatureRep`** (`Representations/Definitions.lean`): Spatial coordinate warps `Equiv.Perm X` and group homomorphisms `G →* Equiv.Perm V`, with equivariant extractors `F (g • I) = ρ g (F I)` (`Representations/Equivariance.lean`).
- **Regularity Subgroups** (`Regularity/Continuous.lean`, `Regularity/Smooth.lean`, `Regularity/Support.lean`): `globalSubgroup`, `continuousSubgroup`, `smoothSubgroup` (`ContDiff ℝ n`), `uniformlyBoundedSubgroup`, `regionSubgroup`, and `finiteSupportSubgroup`.

## Main Propositions and Theorems

- **Group & Action Instances:** `Group (LocalAffine X)`, `Group (LocalNonlinear X)` (via `Pi.group`), `MulAction (LocalAffine X) (X → ℝ)`, `MulAction (LocalNonlinear X) (X → ℝ)`.
- **Group Embedding:** `LocalAffine.toNonlinearHom : LocalAffine X →* LocalNonlinear X` is an injective group homomorphism (`LocalAffine.toNonlinear_injective`) compatible with image action (`LocalAffine.toNonlinear_act`).
- **Interaction with Spatial Coordinate Warps (`geomAct_localNonlinear_comm`):** Proves the interaction identity $\text{geomAct}(\sigma, h \cdot I) = (x \mapsto h(\sigma^{-1} x)) \cdot \text{geomAct}(\sigma, I)$, while global contrast transforms commute (`geomAct_globalNonlinear_comm`). *Note:* A full `SemidirectProduct` group structure on $\text{Equiv.Perm } X \ltimes \text{LocalNonlinear } X$ is **not** constructed in this formalization; only the action-level commutation/conjugation identity is proved.
- **Stabilizer Obstruction:** `stabilizer_obstruction` and `no_equivariant_extractor_of_fixed_image_free_rep` show nontrivial equivariant extractors cannot exist unconditionally on fixed images.
- **Faithfulness vs. Single-Image Non-Identifiability:** `FaithfulSMul` holds on the full space `X → ℝ`, but `single_image_not_identifiable` proves distinct transforms can coincide on a single non-constant image.
- **Counterexamples (`ContrastCounterexamples/Main.lean`):**
  - `zero_scale_not_invertible` & `zero_scale_collapses_images`
  - `negative_scale_not_strictMono`
  - `bounded_range_one_two_fails` (fixed scale bounds `[1, 2]` are not closed under multiplication or inversion)
  - `clamp01_not_strictMono` & `clamp01_no_left_inverse`

## Proof Status

- **Verification status:** `VERIFIED` — `lake build` and `lake exe local_contrast_group` compile and execute cleanly with exit code `0`.
- **Axioms & `sorry`:** Zero `sorry`, `admit`, or custom `axiom` declarations exist in any project `.lean` file. Proofs rely only on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) and imported Mathlib4 theorems.

## Assumptions and Limitations

**Epistemological boundary:** Formal mathematical validity of `LocalAffine X` and `LocalNonlinear X` as groups in Lean 4 **does not** establish that real medical-imaging contrast variations follow these laws, nor does it guarantee that an equivariant neural network will outperform standard baselines empirically.

## Repository Structure

```text
local-contrast-groups-lean/
├── LICENSE
├── README.md
├── FINAL_REPORT.md
├── lean-toolchain               # leanprover/lean4:v4.38.0-rc2
├── lakefile.toml
├── Main.lean
├── LocalAffine/                 # Definitions, Group, ImageAction
├── LocalNonlinear/              # Definitions, Group, Embedding
├── Representations/             # Definitions, Equivariance
├── Regularity/                  # Continuous, Smooth, Support
└── ContrastCounterexamples/     # Explicit failure counterexamples
```

## Requirements

- Lean `4.38.0-rc2` (via `elan`)
- Mathlib4 (pinned in `lakefile.toml` at commit `4e95ee4ac15186b07df57fe603d8961511ff78a0`)

## Installation & Reproduction

```bash
git clone https://github.com/YMA0G0/local-contrast-groups-lean.git
cd local-contrast-groups-lean
lake exe cache get   # optional: fetch prebuilt Mathlib oleans
lake build
lake exe local_contrast_group
# Expected output: All LocalContrastGroup modules verified.
```

## References

- The Lean FRO & Mathlib Community: *Mathlib4* (`https://github.com/leanprover-community/mathlib4`, Apache-2.0).

## License

Project `.lean` sources and documentation are licensed under the MIT License ([LICENSE](LICENSE)). Mathlib4 is a separate dependency licensed under Apache-2.0.
