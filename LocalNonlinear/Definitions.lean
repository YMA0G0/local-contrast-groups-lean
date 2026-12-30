import Mathlib.Basic.Real.Basic
import Mathlib.Order.Hom.Basic

/-!
# Stage B: Local Nonlinear Contrast Transformations — Definitions

Defines `ContrastOrderIso := ℝ ≃o ℝ` (reusing Mathlib's `OrderIso`) and
`LocalNonlinear X := X → (ℝ ≃o ℝ)` as the pointwise function space of
strictly monotone bijections on `ℝ`.
-/

/-- A single-pixel nonlinear contrast transformation is an order isomorphism `ℝ ≃o ℝ`,
which is automatically bijective, strictly monotone increasing, and invertible. -/
abbrev ContrastOrderIso := ℝ ≃o ℝ

/-- A local nonlinear contrast transformation on domain `X` assigns an order
isomorphism `ℝ ≃o ℝ` to each pixel `x : X`. This is the pointwise function space
`X → (ℝ ≃o ℝ)`. -/
abbrev LocalNonlinear (X : Type*) := X → ContrastOrderIso

namespace LocalNonlinear

variable {X : Type*}

/-- Every pointwise component `h x : ℝ → ℝ` is bijective. -/
theorem component_bijective (h : LocalNonlinear X) (x : X) :
    Function.Bijective (h x) :=
  (h x).bijective

/-- Every pointwise component `h x : ℝ → ℝ` is strictly monotone increasing. -/
theorem component_strictMono (h : LocalNonlinear X) (x : X) :
    StrictMono (h x) :=
  (h x).strictMono

/-- Pointwise evaluation of a local nonlinear transformation on an image `I : X → ℝ`. -/
def act (h : LocalNonlinear X) (I : X → ℝ) : X → ℝ :=
  fun x => h x (I x)

@[simp]
lemma act_apply (h : LocalNonlinear X) (I : X → ℝ) (x : X) :
    act h I x = h x (I x) := rfl

end LocalNonlinear
