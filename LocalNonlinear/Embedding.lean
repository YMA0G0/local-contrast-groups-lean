import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import LocalAffine.Group
import LocalAffine.ImageAction
import LocalNonlinear.Group

/-!
# Stage B: Embedding of `LocalAffine X` into `LocalNonlinear X`

Constructs an explicit injective group homomorphism `LocalAffine X →* LocalNonlinear X`,
proving that every positive local affine transformation is a local nonlinear monotone
bijection, and that the embedding preserves composition, identity, and image action.
-/

namespace LocalAffine

variable {X : Type*}

/-- Convert a single-pixel positive affine map `y ↦ a * y + b` (with `0 < a`)
into an order isomorphism `ℝ ≃o ℝ`. -/
noncomputable def affineOrderIso (a b : ℝ) (ha : 0 < a) : ContrastOrderIso where
  toFun y := a * y + b
  invFun y := (y - b) / a
  left_inv y := by
    have hne : a ≠ 0 := ne_of_gt ha
    field_simp [hne]
    ring
  right_inv y := by
    have hne : a ≠ 0 := ne_of_gt ha
    field_simp [hne]
    ring
  map_rel_iff' {y₁ y₂} := by
    simp only [Equiv.coe_fn_mk]
    constructor
    · intro h
      have : a * y₁ ≤ a * y₂ := by linarith
      exact le_of_mul_le_mul_left this ha
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h ha.le
      linarith

@[simp]
lemma affineOrderIso_apply (a b : ℝ) (ha : 0 < a) (y : ℝ) :
    affineOrderIso a b ha y = a * y + b := rfl

/-- Explicit embedding of `LocalAffine X` into `LocalNonlinear X`. -/
noncomputable def toNonlinear (g : LocalAffine X) : LocalNonlinear X :=
  fun x => affineOrderIso (g.scale x) (g.bias x) (g.scale_pos x)

@[simp]
lemma toNonlinear_apply (g : LocalAffine X) (x : X) (y : ℝ) :
    g.toNonlinear x y = g.scale x * y + g.bias x := rfl

/-- The embedding preserves identity. -/
theorem toNonlinear_one : (1 : LocalAffine X).toNonlinear = 1 := by
  ext x y
  simp

/-- The embedding preserves composition. -/
theorem toNonlinear_mul (g₁ g₂ : LocalAffine X) :
    (g₁ * g₂).toNonlinear = g₁.toNonlinear * g₂.toNonlinear := by
  ext x y
  simp [ContrastOrderIso.mul_apply]
  ring

/-- Bundled group homomorphism `LocalAffine X →* LocalNonlinear X`. -/
noncomputable def toNonlinearHom : LocalAffine X →* LocalNonlinear X where
  toFun := toNonlinear
  map_one' := toNonlinear_one
  map_mul' := toNonlinear_mul

/-- The embedding `toNonlinear` is injective (faithful). -/
theorem toNonlinear_injective :
    Function.Injective (toNonlinear : LocalAffine X → LocalNonlinear X) := by
  intro g₁ g₂ h
  ext x
  · have h1 := congrFun (congrArg (fun f => (f x : ℝ → ℝ)) h) 1
    have h0 := congrFun (congrArg (fun f => (f x : ℝ → ℝ)) h) 0
    simp only [toNonlinear_apply, mul_one, mul_zero, zero_add] at h0 h1
    linarith
  · have h0 := congrFun (congrArg (fun f => (f x : ℝ → ℝ)) h) 0
    simp only [toNonlinear_apply, mul_zero, zero_add] at h0
    exact h0

/-- Compatibility of the embedding with the image action. -/
theorem toNonlinear_act (g : LocalAffine X) (I : X → ℝ) :
    LocalNonlinear.act g.toNonlinear I = LocalAffine.act g I := by
  ext x
  simp [LocalNonlinear.act, LocalAffine.act]

end LocalAffine
