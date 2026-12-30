import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import LocalAffine.Group

/-!
# Stage E: Smooth Scale and Bias Fields

For a normed real vector space `E` and smoothness order `n : WithTop ℕ∞`,
proves that `C^n` (including `C^∞`, i.e., `n = ⊤`) local affine transformations
form a `Subgroup (LocalAffine E)`.

In particular, a `C^n` strictly positive function `a : E → ℝ` has a `C^n`
reciprocal `a⁻¹` (via `ContDiff.inv`), so smoothness is preserved under both
composition and inversion.
-/

namespace LocalAffine

section Smooth

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : WithTop ℕ∞)

/-- `C^n`-smooth local affine contrast transformations form a `Subgroup (LocalAffine E)`. -/
noncomputable def smoothSubgroup : Subgroup (LocalAffine E) where
  carrier := { g | ContDiff ℝ n g.scale ∧ ContDiff ℝ n g.bias }
  one_mem' := ⟨contDiff_const, contDiff_const⟩
  mul_mem' {_g₁ _g₂} h₁ h₂ :=
    ⟨h₁.1.mul h₂.1, (h₁.1.mul h₂.2).add h₁.2⟩
  inv_mem' {g} hg :=
    ⟨hg.1.inv (fun x => ne_of_gt (g.scale_pos x)),
     hg.2.neg.mul (hg.1.inv (fun x => ne_of_gt (g.scale_pos x)))⟩

/-- Note that `g⁻¹.bias = fun x => -g.bias x / g.scale x = fun x => -g.bias x * (g.scale x)⁻¹`.
Let's verify that `inv_mem'` matches `LocalAffine.inv` definitionally. -/
theorem smoothSubgroup_inv_mem {g : LocalAffine E}
    (h : g ∈ smoothSubgroup E n) :
    g⁻¹ ∈ smoothSubgroup E n :=
  (smoothSubgroup E n).inv_mem h

/-- The subtype of smooth local affine transformations inherits a `Group` instance. -/
noncomputable example : Group ↥(smoothSubgroup E n) := inferInstance

end Smooth

end LocalAffine
