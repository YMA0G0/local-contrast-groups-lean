import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import LocalAffine.Definitions

/-!
# Stage A: Local Affine Contrast Transformations — Group Structure

Proves closure, associativity, left/right identity, and left/right inverse for
`LocalAffine X`, and equips `LocalAffine X` with a `Group` instance.
-/

namespace LocalAffine

variable {X : Type*}

instance : Mul (LocalAffine X) := ⟨comp⟩
instance : One (LocalAffine X) := ⟨id⟩
noncomputable instance : Inv (LocalAffine X) := ⟨inv⟩

@[simp] lemma mul_scale (g₁ g₂ : LocalAffine X) (x : X) :
    (g₁ * g₂).scale x = g₁.scale x * g₂.scale x := rfl

@[simp] lemma mul_bias (g₁ g₂ : LocalAffine X) (x : X) :
    (g₁ * g₂).bias x = g₁.scale x * g₂.bias x + g₁.bias x := rfl

@[simp] lemma one_scale (x : X) : (1 : LocalAffine X).scale x = 1 := rfl

@[simp] lemma one_bias (x : X) : (1 : LocalAffine X).bias x = 0 := rfl

@[simp] lemma inv_scale (g : LocalAffine X) (x : X) :
    g⁻¹.scale x = (g.scale x)⁻¹ := rfl

@[simp] lemma inv_bias (g : LocalAffine X) (x : X) :
    g⁻¹.bias x = -(g.bias x) / g.scale x := rfl

/-- Closure under composition (witnessed by `comp` / `*` returning `LocalAffine X`). -/
theorem closure_comp (g₁ g₂ : LocalAffine X) :
    ∀ x, 0 < (g₁ * g₂).scale x :=
  (g₁ * g₂).scale_pos

/-- Associativity of composition for `LocalAffine X`. -/
theorem comp_assoc (g₁ g₂ g₃ : LocalAffine X) :
    (g₁ * g₂) * g₃ = g₁ * (g₂ * g₃) := by
  ext x <;> simp <;> ring

/-- Left identity law for `LocalAffine X`. -/
theorem one_comp (g : LocalAffine X) : 1 * g = g := by
  ext x <;> simp

/-- Right identity law for `LocalAffine X`. -/
theorem comp_one (g : LocalAffine X) : g * 1 = g := by
  ext x <;> simp

/-- Left inverse law for `LocalAffine X`. -/
theorem inv_comp (g : LocalAffine X) : g⁻¹ * g = 1 := by
  ext x
  · simp [ne_of_gt (g.scale_pos x)]
  · simp only [mul_bias, inv_scale, inv_bias, one_bias]
    have h : g.scale x ≠ 0 := ne_of_gt (g.scale_pos x)
    field_simp [h]
    ring

/-- Right inverse law for `LocalAffine X`. -/
theorem comp_inv (g : LocalAffine X) : g * g⁻¹ = 1 := by
  ext x
  · simp [ne_of_gt (g.scale_pos x)]
  · simp only [mul_bias, inv_bias, one_bias]
    have h : g.scale x ≠ 0 := ne_of_gt (g.scale_pos x)
    field_simp [h]
    ring

noncomputable instance : Group (LocalAffine X) where
  mul := (· * ·)
  mul_assoc := comp_assoc
  one := 1
  one_mul := one_comp
  mul_one := comp_one
  inv := (·⁻¹)
  inv_mul_cancel := inv_comp

/-- Explicit right-inverse lemma matching the `Group` instance. -/
theorem mul_inv_cancel_explicit (g : LocalAffine X) : g * g⁻¹ = 1 :=
  comp_inv g

end LocalAffine
