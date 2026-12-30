import Mathlib.Algebra.Group.Pi.Basic
import LocalNonlinear.Definitions

/-!
# Stage B: Local Nonlinear Contrast Transformations — Group Structure

Equips `ContrastOrderIso := ℝ ≃o ℝ` with a `Group` instance where multiplication
is function composition (`g.trans f`, so `(f * g) y = f (g y)`), identity is
`OrderIso.refl ℝ`, and inverse is `OrderIso.symm`.

Then `LocalNonlinear X := X → ContrastOrderIso` automatically inherits `Group`
via Mathlib's `Pi.group` instance, demonstrating that `LocalNonlinear X` is a
pointwise function space of groups.
-/

namespace ContrastOrderIso

instance : Group ContrastOrderIso where
  mul f g := g.trans f
  mul_assoc f g h := by ext y; rfl
  one := OrderIso.refl ℝ
  one_mul f := by ext y; rfl
  mul_one f := by ext y; rfl
  inv f := f.symm
  inv_mul_cancel f := by ext y; exact f.symm_apply_apply y

@[simp]
lemma mul_apply (f g : ContrastOrderIso) (y : ℝ) :
    (f * g) y = f (g y) := rfl

@[simp]
lemma one_apply (y : ℝ) : (1 : ContrastOrderIso) y = y := rfl

@[simp]
lemma inv_apply (f : ContrastOrderIso) (y : ℝ) :
    f⁻¹ y = f.symm y := rfl

end ContrastOrderIso

namespace LocalNonlinear

variable {X : Type*}

/-- `LocalNonlinear X` is a `Group` via Mathlib's `Pi.group` on `X → ContrastOrderIso`. -/
example : Group (LocalNonlinear X) := inferInstance

/-- Explicit closure under pointwise composition. -/
theorem comp_apply (h₁ h₂ : LocalNonlinear X) (x : X) (y : ℝ) :
    (h₁ * h₂) x y = h₁ x (h₂ x y) := rfl

/-- Explicit associativity. -/
theorem comp_assoc (h₁ h₂ h₃ : LocalNonlinear X) :
    (h₁ * h₂) * h₃ = h₁ * (h₂ * h₃) := mul_assoc h₁ h₂ h₃

/-- Explicit identity existence (`1 : LocalNonlinear X`). -/
theorem one_apply (x : X) (y : ℝ) :
    (1 : LocalNonlinear X) x y = y := rfl

/-- Explicit left and right inverse laws. -/
theorem inv_comp (h : LocalNonlinear X) : h⁻¹ * h = 1 := inv_mul_cancel h
theorem comp_inv (h : LocalNonlinear X) : h * h⁻¹ = 1 := mul_inv_cancel h

/-- `LocalNonlinear X` acts on image space `X → ℝ` by pointwise intensity evaluation. -/
instance : MulAction (LocalNonlinear X) (X → ℝ) where
  smul := act
  one_smul I := by ext x; rfl
  mul_smul h₁ h₂ I := by ext x; rfl

@[simp]
lemma smul_def (h : LocalNonlinear X) (I : X → ℝ) :
    h • I = act h I := rfl

end LocalNonlinear
