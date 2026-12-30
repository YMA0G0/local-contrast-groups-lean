import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Topology.Algebra.Field
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import LocalAffine.Group

/-!
# Stage E & F: Continuity, Global Affine, and Bounded Scale Subgroups

1. `continuousSubgroup`: continuous scale and bias fields on a topological space `X`
   form a `Subgroup (LocalAffine X)`.
2. `globalSubgroup`: spatially constant positive affine transformations `(a, b)`
   form a `Subgroup (LocalAffine X)` (Stage F1).
3. `uniformlyBoundedSubgroup`: scale fields bounded away from `0` and `∞`
   (`∃ m M, 0 < m ∧ ∀ x, m ≤ g.scale x ∧ g.scale x ≤ M`) form a `Subgroup`.
4. Fixed-interval bounds `[m, M]` (with `1 < M`) are NOT closed under composition
   or inversion.
-/

namespace LocalAffine

section Continuous

variable (X : Type*) [TopologicalSpace X]

/-- Continuous local affine transformations form a subgroup of `LocalAffine X`. -/
noncomputable def continuousSubgroup : Subgroup (LocalAffine X) where
  carrier := { g | Continuous g.scale ∧ Continuous g.bias }
  one_mem' := ⟨continuous_const, continuous_const⟩
  mul_mem' {_g₁ _g₂} h₁ h₂ :=
    ⟨h₁.1.mul h₂.1, (h₁.1.mul h₂.2).add h₁.2⟩
  inv_mem' {g} hg :=
    ⟨hg.1.inv₀ (fun x => ne_of_gt (g.scale_pos x)),
     hg.2.neg.div hg.1 (fun x => ne_of_gt (g.scale_pos x))⟩

/-- The subtype of continuous local affine transformations inherits a `Group` instance. -/
noncomputable example : Group ↥(continuousSubgroup X) := inferInstance

end Continuous

section GlobalAffine

variable (X : Type*)

/-- Spatially constant (global) positive affine transformations form a subgroup
of `LocalAffine X` (Stage F1). -/
noncomputable def globalSubgroup : Subgroup (LocalAffine X) where
  carrier := { g | (∀ x y, g.scale x = g.scale y) ∧ (∀ x y, g.bias x = g.bias y) }
  one_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  mul_mem' {_g₁ _g₂} h₁ h₂ :=
    ⟨fun x y => by simp [h₁.1 x y, h₂.1 x y],
     fun x y => by simp [h₁.1 x y, h₂.2 x y, h₁.2 x y]⟩
  inv_mem' {g} hg :=
    ⟨fun x y => by simp [hg.1 x y],
     fun x y => by simp [hg.1 x y, hg.2 x y]⟩

/-- Global affine transformations form a `Group`. -/
noncomputable example : Group ↥(globalSubgroup X) := inferInstance

end GlobalAffine

section BoundedScale

variable (X : Type*)

/-- Uniformly bounded positive scale fields (without fixing `m, M` in advance):
`∃ m M, 0 < m ∧ ∀ x, m ≤ g.scale x ∧ g.scale x ≤ M`.
This class IS closed under composition and inversion, forming a `Subgroup`. -/
noncomputable def uniformlyBoundedSubgroup : Subgroup (LocalAffine X) where
  carrier := { g | ∃ m M : ℝ, 0 < m ∧ ∀ x, m ≤ g.scale x ∧ g.scale x ≤ M }
  one_mem' := ⟨1, 1, zero_lt_one, fun _ => ⟨le_rfl, le_rfl⟩⟩
  mul_mem' {g₁ g₂} h₁ h₂ := by
    rcases h₁ with ⟨m₁, M₁, hm₁, hb₁⟩
    rcases h₂ with ⟨m₂, M₂, hm₂, hb₂⟩
    refine ⟨m₁ * m₂, M₁ * M₂, mul_pos hm₁ hm₂, fun x => ?_⟩
    obtain ⟨h1l, h1u⟩ := hb₁ x
    obtain ⟨h2l, h2u⟩ := hb₂ x
    exact ⟨mul_le_mul h1l h2l hm₂.le (le_trans hm₁.le h1l),
           mul_le_mul h1u h2u (g₂.scale_pos x).le (le_trans hm₁.le (le_trans h1l h1u))⟩
  inv_mem' {g} hg := by
    rcases hg with ⟨m, M, hm, hb⟩
    by_cases hX : Nonempty X
    · obtain ⟨x₀⟩ := hX
      have hM_pos : 0 < M := lt_of_lt_of_le hm (le_trans (hb x₀).1 (hb x₀).2)
      refine ⟨M⁻¹, m⁻¹, inv_pos.mpr hM_pos, fun x => ?_⟩
      obtain ⟨hl, hu⟩ := hb x
      exact ⟨inv_anti₀ (g.scale_pos x) hu, inv_anti₀ hm hl⟩
    · refine ⟨1, 1, zero_lt_one, fun x => (hX ⟨x⟩).elim⟩

/-- In contrast, a FIXED bound `m ≤ g.scale x ≤ M` with `1 < M` is NOT closed
under composition (provided `X` is nonempty). -/
theorem fixed_bound_not_mul_closed [Nonempty X] {m M : ℝ} (hm : 0 < m) (hle : m ≤ M)
    (hM : 1 < M) :
    ∃ g : LocalAffine X,
      (∀ x, m ≤ g.scale x ∧ g.scale x ≤ M) ∧
      ¬ (∀ x, m ≤ (g * g).scale x ∧ (g * g).scale x ≤ M) := by
  let x₀ : X := Classical.arbitrary X
  have hM_pos : 0 < M := by linarith
  refine ⟨⟨fun _ => M, fun _ => 0, fun _ => hM_pos⟩,
    fun _ => ⟨hle, le_rfl⟩, ?_⟩
  intro h
  have hmul := (h x₀).2
  simp only [mul_scale] at hmul
  nlinarith

/-- A FIXED bound `m ≤ g.scale x ≤ M` with `1 < M` and `1 ≤ m` (or `m * M > 1`)
is NOT closed under inversion. -/
theorem fixed_bound_not_inv_closed [Nonempty X] {m M : ℝ} (hm : 1 ≤ m) (hle : m ≤ M)
    (hM : 1 < M) :
    ∃ g : LocalAffine X,
      (∀ x, m ≤ g.scale x ∧ g.scale x ≤ M) ∧
      ¬ (∀ x, m ≤ g⁻¹.scale x ∧ g⁻¹.scale x ≤ M) := by
  let x₀ : X := Classical.arbitrary X
  have hM_pos : 0 < M := by linarith
  refine ⟨⟨fun _ => M, fun _ => 0, fun _ => hM_pos⟩,
    fun _ => ⟨hle, le_rfl⟩, ?_⟩
  intro h
  have hinv := (h x₀).1
  simp only [inv_scale] at hinv
  have hlt : M⁻¹ < 1 := inv_lt_one_of_one_lt₀ hM
  linarith

end BoundedScale

end LocalAffine
