import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic.Ring
import LocalAffine.Group

/-!
# Stage A: Local Affine Contrast Transformations — Image Action

Defines the image space `X → ℝ` and the pointwise affine contrast action
`act g I x = g.scale x * I x + g.bias x`.
Proves that `act` is a `MulAction (LocalAffine X) (X → ℝ)` and that group
composition corresponds exactly to composition of image transformations.
-/

namespace LocalAffine

variable {X : Type*}

/-- Pointwise action of a local affine contrast transformation on an image `I : X → ℝ`. -/
def act (g : LocalAffine X) (I : X → ℝ) : X → ℝ :=
  fun x => g.scale x * I x + g.bias x

@[simp]
lemma act_apply (g : LocalAffine X) (I : X → ℝ) (x : X) :
    act g I x = g.scale x * I x + g.bias x := rfl

/-- The identity transformation acts trivially on every image. -/
theorem act_one (I : X → ℝ) : act (1 : LocalAffine X) I = I := by
  ext x
  simp

/-- Group composition corresponds exactly to composition of image transformations,
proved at every pixel `x`. -/
theorem act_comp_pixel (g₁ g₂ : LocalAffine X) (I : X → ℝ) (x : X) :
    act (g₁ * g₂) I x = act g₁ (act g₂ I) x := by
  simp [act]
  ring

/-- Group composition corresponds exactly to composition of image transformations. -/
theorem act_comp (g₁ g₂ : LocalAffine X) (I : X → ℝ) :
    act (g₁ * g₂) I = act g₁ (act g₂ I) := by
  ext x
  exact act_comp_pixel g₁ g₂ I x

instance : MulAction (LocalAffine X) (X → ℝ) where
  smul := act
  one_smul := act_one
  mul_smul := act_comp

@[simp]
lemma smul_def (g : LocalAffine X) (I : X → ℝ) :
    g • I = act g I := rfl

end LocalAffine
