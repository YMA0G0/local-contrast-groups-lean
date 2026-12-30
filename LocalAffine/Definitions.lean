import Mathlib.Basic.Real.Basic

/-!
# Stage A: Local Affine Contrast Transformations — Definitions

Defines `LocalAffine X`, the space of spatially varying positive affine contrast
transformations on an arbitrary pixel domain `X`:
  `(A_g I)(x) = g.scale x * I x + g.bias x`
with `∀ x, 0 < g.scale x`.
-/

/-- A local affine contrast transformation on domain `X`, consisting of a strictly
positive pointwise scale field `scale : X → ℝ` and a pointwise bias field `bias : X → ℝ`. -/
@[ext]
structure LocalAffine (X : Type*) where
  scale : X → ℝ
  bias : X → ℝ
  scale_pos : ∀ x, 0 < scale x

namespace LocalAffine

variable {X : Type*}

/-- Pointwise composition of local affine transformations:
`(a₁, b₁) ⋆ (a₂, b₂) = (a₁ * a₂, a₁ * b₂ + b₁)`. -/
def comp (g₁ g₂ : LocalAffine X) : LocalAffine X where
  scale x := g₁.scale x * g₂.scale x
  bias x := g₁.scale x * g₂.bias x + g₁.bias x
  scale_pos x := mul_pos (g₁.scale_pos x) (g₂.scale_pos x)

/-- Identity local affine transformation `(1, 0)`. -/
def id : LocalAffine X where
  scale _ := 1
  bias _ := 0
  scale_pos _ := zero_lt_one

/-- Inverse local affine transformation `(1/a, -b/a)`. -/
noncomputable def inv (g : LocalAffine X) : LocalAffine X where
  scale x := (g.scale x)⁻¹
  bias x := -(g.bias x) / g.scale x
  scale_pos x := inv_pos.mpr (g.scale_pos x)

end LocalAffine
