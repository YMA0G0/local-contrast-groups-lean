import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import LocalAffine.ImageAction
import Regularity.Continuous
import Regularity.Support

/-!
# Stage G: Formal Counterexamples and Negative Results

Constructs concrete Lean-verified counterexamples for five invalid assumptions:
1. Allowing zero scale (`a = 0`) destroys invertibility (yields a monoid, not a group).
2. Allowing negative scale (`a = -1`) violates strict monotonicity.
3. Fixed bounded parameter ranges (e.g. `scale ∈ [1, 2]`) fail closure under
   composition and inversion.
4. Arbitrary contrast augmentations such as intensity clamping `max 0 (min 1 y)`
   are non-injective and lack inverses, so they cannot form a group.
5. A single image does NOT uniquely identify the applied contrast transformation
   (even a non-constant image has nontrivial stabilizer).
-/

namespace Counterexamples

/-! ## 1. Zero scale is not invertible -/

/-- Unconstrained affine contrast parameters `(a, b)` without `0 < a`. -/
structure UnconstrainedAffine (X : Type*) where
  scale : X → ℝ
  bias : X → ℝ

def UnconstrainedAffine.comp {X : Type*} (g₁ g₂ : UnconstrainedAffine X) :
    UnconstrainedAffine X where
  scale x := g₁.scale x * g₂.scale x
  bias x := g₁.scale x * g₂.bias x + g₁.bias x

def UnconstrainedAffine.id (X : Type*) : UnconstrainedAffine X where
  scale _ := 1
  bias _ := 0

/-- The zero-scale element `(0, 0)` has no left or right inverse in `UnconstrainedAffine`. -/
theorem zero_scale_not_invertible :
    let g₀ : UnconstrainedAffine Unit := ⟨fun _ => 0, fun _ => 0⟩
    ¬ ∃ h : UnconstrainedAffine Unit,
      UnconstrainedAffine.comp g₀ h = UnconstrainedAffine.id Unit := by
  intro g₀ ⟨h, heq⟩
  have hs := congrFun (congrArg UnconstrainedAffine.scale heq) ()
  simp [UnconstrainedAffine.comp, UnconstrainedAffine.id, g₀] at hs

/-- Zero-scale collapses distinct images to the same output (non-injective action). -/
theorem zero_scale_collapses_images :
    let act : (Unit → ℝ) → (Unit → ℝ) := fun _ _ => 0
    ∃ I₁ I₂ : Unit → ℝ, I₁ ≠ I₂ ∧ act I₁ = act I₂ := by
  refine ⟨fun _ => 0, fun _ => 1, ?_, rfl⟩
  intro h
  have := congrFun h ()
  norm_num at this

/-! ## 2. Negative scale violates strict monotonicity -/

/-- A negative-scale affine map `y ↦ -1 * y + 0` is NOT strictly monotone increasing. -/
theorem negative_scale_not_strictMono :
    ¬ StrictMono (fun y : ℝ => (-1 : ℝ) * y + 0) := by
  intro h
  have hlt : (0 : ℝ) < 1 := zero_lt_one
  have := h hlt
  norm_num at this

/-! ## 3. Bounded parameter range `[1, 2]` is not closed under composition or inversion -/

/-- Concrete counterexample on `X = Unit`: `g = (2, 0)` has `scale ∈ [1, 2]`,
but `(g * g).scale () = 4 ∉ [1, 2]` and `g⁻¹.scale () = 1/2 ∉ [1, 2]`. -/
theorem bounded_range_one_two_fails :
    ∃ g : LocalAffine Unit,
      (1 ≤ g.scale () ∧ g.scale () ≤ 2) ∧
      ¬ (1 ≤ (g * g).scale () ∧ (g * g).scale () ≤ 2) ∧
      ¬ (1 ≤ g⁻¹.scale () ∧ g⁻¹.scale () ≤ 2) := by
  let g : LocalAffine Unit := ⟨fun _ => 2, fun _ => 0, fun _ => by norm_num⟩
  refine ⟨g, ⟨by norm_num [g], by norm_num [g]⟩, ?_, ?_⟩
  · intro h
    have h2 := h.2
    simp only [LocalAffine.mul_scale, g] at h2
    norm_num at h2
  · intro h
    have h1 := h.1
    simp only [LocalAffine.inv_scale, g] at h1
    norm_num at h1

/-! ## 4. Arbitrary contrast augmentation (clamping) is not a group -/

/-- Intensity clamping to `[0, 1]`. -/
def clamp01 (y : ℝ) : ℝ := max 0 (min 1 y)

/-- Clamping is not injective (`clamp01 (-1) = clamp01 0 = 0`), hence has no left inverse. -/
theorem clamp01_no_left_inverse :
    ¬ ∃ inv : ℝ → ℝ, ∀ y : ℝ, inv (clamp01 y) = y := by
  rintro ⟨inv, hinv⟩
  have h0 : clamp01 0 = 0 := by norm_num [clamp01]
  have hm1 : clamp01 (-1) = 0 := by norm_num [clamp01]
  have e0 := hinv 0
  have em1 := hinv (-1)
  rw [h0] at e0
  rw [hm1] at em1
  linarith

/-- Clamping is not strictly monotone (`0 < 1`? No, `-1 < 0` yet `clamp01 (-1) = clamp01 0`). -/
theorem clamp01_not_strictMono : ¬ StrictMono clamp01 := by
  intro h
  have hlt : (-1 : ℝ) < 0 := by norm_num
  have := h hlt
  have h0 : clamp01 0 = 0 := by norm_num [clamp01]
  have hm1 : clamp01 (-1) = 0 := by norm_num [clamp01]
  linarith

/-! ## 5. Single image does not uniquely identify the contrast transformation -/

/-- Concrete counterexample on `X = Bool`: even for a non-constant image
`I true = 1, I false = 0`, two distinct `LocalAffine Bool` elements produce the
exact same transformed image. -/
theorem nonconstant_image_non_identifiable :
    let I : Bool → ℝ := fun b => if b then 1 else 0
    ∃ g₁ g₂ : LocalAffine Bool, g₁ ≠ g₂ ∧ g₁ • I = g₂ • I := by
  intro I
  let g₁ : LocalAffine Bool := 1
  let g₂ : LocalAffine Bool :=
    { scale := fun _ => 2
      bias := fun b => if b then -1 else 0
      scale_pos := fun _ => by norm_num }
  refine ⟨g₁, g₂, ?_, ?_⟩
  · intro h
    have hs := congrFun (congrArg LocalAffine.scale h) true
    norm_num [g₁, g₂] at hs
  · ext b
    cases b <;> (simp [LocalAffine.smul_def, LocalAffine.act, g₁, g₂, I]; try norm_num)

end Counterexamples
