# Formal Verification of Local Contrast Transformation Groups in Lean 4

## Environment & Build Configuration

- **Lean version**: `Lean (version 4.38.0-rc2, x86_64-unknown-linux-gnu, commit f0762daa887268d43a6198ba4c4eed7f8e3ad59b, Release)` (`lean-toolchain`: `leanprover/lean4:v4.38.0-rc2`)
- **Lake version**: `5.0.0-src+f0762da`
- **Mathlib4**: local checkout at `<MATHLIB4_PATH>`, commit `4e95ee4ac1` (`chore: unsqueeze terminal simp's (#46206)`)
- **Build configuration**: `lakefile.toml` with `pp.unicode.fun = true`, `relaxedAutoImplicit = false`, `weak.linter.mathlibStandardSet = true`, `maxSynthPendingDepth = 3`, libraries `LocalAffine`, `LocalNonlinear`, `Representations`, `Regularity`, `ContrastCounterexamples`, and executable `local_contrast_group` (`Main.lean`).
- **Compilation status**: Clean full build (`lake build`) and executable run (`lake exe local_contrast_group`) succeeded with exit code `0`, printing `All LocalContrastGroup modules verified.`, with zero `sorry`, `admit`, or custom `axiom` declarations.

---

## Stage H: Mathematical Comparison Table

| Transformation family | Group? | Local? | Nonlinear? | Main restrictions | Lean backing |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Global affine** | **Yes** (subgroup of `LocalAffine X`) | No | No | Positive constant scale `0 < a` | `LocalAffine.globalSubgroup` (`Regularity/Continuous.lean`) |
| **Local affine** | **Yes** (`Group (LocalAffine X)`) | Yes | No | Pointwise positive scale field `∀ x, 0 < scale x` | `LocalAffine.instGroup` (`LocalAffine/Group.lean`) |
| **Local monotone bijections** | **Yes** (`Group (LocalNonlinear X)`) | Yes | Yes | Pointwise order isomorphism `ℝ ≃o ℝ` (bijective, strictly monotone, invertible) | `ContrastOrderIso.instGroup`, `Pi.group` (`LocalNonlinear/Group.lean`) |
| **Uniformly bounded local affine** | **Yes** (existential bounds `∃ m M, 0 < m ∧ ...`) | Yes | No | Bounds `m, M` are *not* fixed in advance | `LocalAffine.uniformlyBoundedSubgroup` (`Regularity/Continuous.lean`) |
| **Fixed-bound local affine** | **No** (for `[m, M]` with `1 < M`, `1 ≤ m`) | Yes | No | Fails both composition and inverse closure | `fixed_bound_not_mul_closed`, `fixed_bound_not_inv_closed` (`Regularity/Continuous.lean`), `bounded_range_one_two_fails` (`ContrastCounterexamples/Main.lean`) |
| **Region-supported actions (fixed `S`)** | **Yes** (`support g ⊆ S`) | Yes | Potentially | Support must stay inside a fixed region `S` | `LocalAffine.regionSubgroup` (`Regularity/Support.lean`) |
| **Finitely supported actions** | **Yes** (`(support g).Finite`) | Yes | Potentially | Finite support; closed under `∪` | `LocalAffine.finiteSupportSubgroup` (`Regularity/Support.lean`) |
| **Overlapping region-supported actions** | **Yes** on `S₁ ∪ S₂`, **No** if restricted to `S₁` or `S₂` individually | Yes | Potentially | Composition expands support into `S₁ ∪ S₂`; non-commutative on `S₁ ∩ S₂` | `support_mul_subset`, `commute_of_disjoint_support` (`Regularity/Support.lean`) |

---

## A. Proven Results

### Stage A: `LocalAffine/`
- `LocalAffine/Definitions.lean`:
  - `LocalAffine` (structure with `scale : X → ℝ`, `bias : X → ℝ`, `scale_pos : ∀ x, 0 < scale x`)
  - `LocalAffine.comp`, `LocalAffine.id`, `LocalAffine.inv`
- `LocalAffine/Group.lean`:
  - `LocalAffine.closure_comp`
  - `LocalAffine.comp_assoc`
  - `LocalAffine.one_comp`
  - `LocalAffine.comp_one`
  - `LocalAffine.inv_comp`
  - `LocalAffine.comp_inv`
  - `LocalAffine.mul_inv_cancel_explicit`
  - `Group (LocalAffine X)` instance
- `LocalAffine/ImageAction.lean`:
  - `LocalAffine.act`
  - `LocalAffine.act_one`
  - `LocalAffine.act_comp_pixel`
  - `LocalAffine.act_comp`
  - `MulAction (LocalAffine X) (X → ℝ)` instance

### Stage B: `LocalNonlinear/`
- `LocalNonlinear/Definitions.lean`:
  - `ContrastOrderIso` (`abbrev ContrastOrderIso := ℝ ≃o ℝ`)
  - `LocalNonlinear` (`abbrev LocalNonlinear (X : Type*) := X → ContrastOrderIso`)
  - `LocalNonlinear.component_bijective`, `LocalNonlinear.component_strictMono`
  - `LocalNonlinear.act`
- `LocalNonlinear/Group.lean`:
  - `Group ContrastOrderIso` instance (reusing `OrderIso.refl`, `OrderIso.trans`, `OrderIso.symm`)
  - `Group (LocalNonlinear X)` via Mathlib's `Pi.group`
  - `LocalNonlinear.comp_apply`, `LocalNonlinear.comp_assoc`, `LocalNonlinear.one_apply`, `LocalNonlinear.inv_comp`, `LocalNonlinear.comp_inv`
  - `MulAction (LocalNonlinear X) (X → ℝ)` instance
- `LocalNonlinear/Embedding.lean`:
  - `LocalAffine.affineOrderIso`
  - `LocalAffine.toNonlinear`
  - `LocalAffine.toNonlinear_one`, `LocalAffine.toNonlinear_mul`
  - `LocalAffine.toNonlinearHom` (`LocalAffine X →* LocalNonlinear X`)
  - `LocalAffine.toNonlinear_injective`
  - `LocalAffine.toNonlinear_act`

### Stage C & D: `Representations/`
- `Representations/Definitions.lean`:
  - `ContrastRep.geomAct`, `ContrastRep.geomAct_one`, `ContrastRep.geomAct_mul`
  - `ContrastRep.geomAct_localNonlinear_comm` (semidirect interaction between spatial coordinate warps and local intensity transforms)
  - `ContrastRep.geomAct_globalNonlinear_comm` (global contrast transforms commute with all spatial coordinate permutations)
  - `ContrastRep.FeatureRep` (`G →* Equiv.Perm V`)
  - `ContrastRep.rep_one`, `ContrastRep.rep_mul`, `ContrastRep.rep_inv`
  - `ContrastRep.LocalAffineRep`, `ContrastRep.LocalNonlinearRep`
- `Representations/Equivariance.lean`:
  - `ContrastRep.IsEquivariant`, `ContrastRep.EquivariantExtractor`
  - `ContrastRep.equivariant_one`, `ContrastRep.equivariant_mul`, `ContrastRep.equivariant_inv`, `ContrastRep.equivariant_smul_eq_iff`
  - `ContrastRep.trivial_extractor_equivariant`
  - `ContrastRep.stabilizer_obstruction`
  - `ContrastRep.no_equivariant_extractor_of_fixed_image_free_rep`

### Stage E & F: `Regularity/`
- `Regularity/Continuous.lean`:
  - `LocalAffine.continuousSubgroup` (`Subgroup (LocalAffine X)` for `[TopologicalSpace X]`)
  - `LocalAffine.globalSubgroup` (`Subgroup (LocalAffine X)`)
  - `LocalAffine.uniformlyBoundedSubgroup` (`Subgroup (LocalAffine X)`)
  - `LocalAffine.fixed_bound_not_mul_closed`, `LocalAffine.fixed_bound_not_inv_closed`
- `Regularity/Smooth.lean`:
  - `LocalAffine.smoothSubgroup` (`Subgroup (LocalAffine E)` for `ContDiff ℝ n`)
  - `LocalAffine.smoothSubgroup_inv_mem`
- `Regularity/Support.lean`:
  - `LocalAffine.support`, `LocalAffine.support_one`, `LocalAffine.support_mul_subset`, `LocalAffine.support_inv`
  - `LocalAffine.regionSubgroup`, `LocalAffine.finiteSupportSubgroup`
  - `LocalAffine.commute_of_disjoint_support`
  - `FaithfulSMul (LocalAffine X) (X → ℝ)` instance
  - `FaithfulSMul (LocalNonlinear X) (X → ℝ)` instance
  - `LocalAffine.single_image_not_identifiable`

### Stage G: `ContrastCounterexamples/Main.lean`
- `Counterexamples.zero_scale_not_invertible`
- `Counterexamples.zero_scale_collapses_images`
- `Counterexamples.negative_scale_not_strictMono`
- `Counterexamples.bounded_range_one_two_fails`
- `Counterexamples.clamp01_no_left_inverse`, `Counterexamples.clamp01_not_strictMono`
- `Counterexamples.nonconstant_image_non_identifiable`

---

## B. Failed Approaches and Compilation Issues Encountered

1. **Module-name collision with `mathlib4`'s `Counterexamples` library**:
   - Initially placing the counterexamples in `Counterexamples/Main.lean` with `[[lean_lib]] name = "Counterexamples"` caused Lake to attempt resolving `Counterexamples.Main` inside `<MATHLIB4_PATH>/Counterexamples/Main.lean` (since `mathlib4` itself defines `lean_lib Counterexamples`).
   - **Resolution**: Renamed the local library directory and `lean_lib` target to `ContrastCounterexamples` (`ContrastCounterexamples/Main.lean`), avoiding the namespace collision with `mathlib4`.
2. **Noncomputable `Real.instInv` and Lake library globs**:
   - `LocalAffine.inv` and `Group (LocalAffine X)` required `noncomputable` because `Real.instInv` in Mathlib is noncomputable.
   - `lakefile.toml` required `globs = ["<Lib>.+"]` so Lake builds submodule trees without needing an extra root `.lean` file per folder.
3. **Mathlib import reorganization in `v4.38.0-rc2` / `mathlib4@4e95ee4ac1`**:
   - `Mathlib.Data.Real.Basic` is deprecated in favor of `Mathlib.Basic.Real.Basic`.
   - `Mathlib.Topology.Instances.Real` does not exist in this `mathlib4` snapshot; `TopologicalSpace ℝ`, `ContinuousMul ℝ`, `ContinuousInv₀ ℝ`, and `ContinuousNeg ℝ` were obtained via `Mathlib.Analysis.RCLike.Basic`.

---

## C. Counterexamples

1. **Zero scale (`a = 0`)**: Collapses all pixel intensities to a constant (`zero_scale_collapses_images`) and has no inverse (`zero_scale_not_invertible`). Unconstrained `(a, b)` forms a monoid, not a group.
2. **Negative scale (`a = -1`)**: Violates strict monotonicity (`negative_scale_not_strictMono`), reversing intensity order.
3. **Fixed bounded scale (`scale ∈ [1, 2]`)**: `g = (2, 0)` lies in `[1, 2]`, but `g * g` has scale `4 ∉ [1, 2]` and `g⁻¹` has scale `1/2 ∉ [1, 2]` (`bounded_range_one_two_fails`).
4. **Intensity clamping (`clamp01 y = max 0 (min 1 y)`)**: Non-injective (`clamp01 (-1) = clamp01 0 = 0`), hence neither strictly monotone (`clamp01_not_strictMono`) nor left-invertible (`clamp01_no_left_inverse`). Arbitrary contrast augmentations do not form a group.
5. **Single-image identifiability**: Even on a non-constant 2-pixel image `I : Bool → ℝ`, distinct transformations `g₁ ≠ g₂` can produce the exact same image `g₁ • I = g₂ • I` (`nonconstant_image_non_identifiable`).

---

## D. Mathematical Conclusions

1. **Can local affine contrast transformations form a Group?**
   Yes. `LocalAffine X` with pointwise `0 < scale x` forms a valid `Group` for any domain `X`.
2. **Can local nonlinear monotone contrast transformations form a Group?**
   Yes. `LocalNonlinear X := X → (ℝ ≃o ℝ)` forms a `Group` as a pointwise function space of the order-isomorphism group `ℝ ≃o ℝ`, and `LocalAffine X` embeds into it as an injective group homomorphism (`LocalAffine.toNonlinearHom`).
3. **Can they act on an image space?**
   Yes. Both `LocalAffine X` and `LocalNonlinear X` have verified `MulAction` instances on `X → ℝ` via pointwise intensity evaluation. Unlike geometric coordinate warps `Equiv.Perm X`, these act fiberwise on pixel intensities; spatially varying contrast actions do not commute with coordinate warps, instead obeying a semidirect relation (`geomAct_localNonlinear_comm`).
4. **Can their actions be represented compositionally?**
   Yes, via group homomorphisms `ρ : G →* Equiv.Perm V` and equivariant extractors `F (g • I) = ρ g (F I)`. However, nontrivial equivariant extractors do not exist unconditionally: by `stabilizer_obstruction`, `ρ g` must fix `F I` whenever `g • I = I`.
5. **Which locality and regularity restrictions preserve the Group structure?**
   - **Preserved**: Global constant affine (`globalSubgroup`), continuous fields (`continuousSubgroup`), `C^n`-smooth fields (`smoothSubgroup`), uniformly bounded positive scale without fixed bounds (`uniformlyBoundedSubgroup`), fixed-region support `support g ⊆ S` (`regionSubgroup`), and finite support (`finiteSupportSubgroup`).
   - **Not preserved**: Fixed-interval scale bounds `[m, M]` (fail composition and inversion) and unions of region-supported classes where the region family is not closed under union.
6. **Under what conditions is the action faithful?**
   The action is **globally faithful** (`FaithfulSMul`) on the full image space `X → ℝ`, meaning `g₁ = g₂` iff `∀ I, g₁ • I = g₂ • I`. It is **not** identifiable from any single image `I` (`single_image_not_identifiable`).
7. **What remains mathematically unresolved?**
   - Existence and explicit construction of *nontrivial* linear/continuous equivariant feature extractors `F : (X → ℝ) → V` for infinite-dimensional `LocalAffine X` / `LocalNonlinear X` when `V` is finite-dimensional (e.g., neural network hidden layers).
   - Integration of intensity-fiber groups with non-bijective spatial sampling/discretization operators (downsampling, pooling, and boundary cropping).

---

## E. Relevance to CCM

These formal results establish that **if** local contrast variations in an imaging modality are modeled as pointwise positive affine maps or pointwise order isomorphisms of `ℝ`, then they admit a rigorous group structure, a well-defined action on image space `X → ℝ`, and a coherent notion of compositional equivariant representation `F(g • I) = ρ(g)F(I)`—distinct from spatial/geometric coordinate equivariance.

**Important epistemological boundary**: Formal mathematical validity of `LocalAffine X` and `LocalNonlinear X` as groups in Lean 4 **does not** establish that real Corneal Confocal Microscopy (CCM) contrast variations follow these transformation laws, nor does it guarantee that a neural network constrained to be equivariant to these groups will achieve better empirical performance on CCM tasks. Empirical relevance must be tested separately on CCM data.
