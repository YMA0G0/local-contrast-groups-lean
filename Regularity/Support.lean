import Mathlib.Algebra.Group.Action.Faithful
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import LocalAffine.ImageAction
import LocalNonlinear.Group

/-!
# Stage E & F: Support, Overlapping Regions, and Transformation Identifiability

1. Defines `support g = { x | g.scale x ≠ 1 ∨ g.bias x ≠ 0 }`.
2. Proves that transformations supported in a fixed region `S : Set X` form a
   `Subgroup (LocalAffine X)` (`regionSubgroup S`).
3. Proves that finitely supported transformations form a `Subgroup (LocalAffine X)`
   (`finiteSupportSubgroup X`).
4. Analyzes overlapping local actions (Stage F5): composition expands support
   into `S₁ ∪ S₂`, disjoint supports commute, and overlapping supports need not commute.
5. Proves global faithfulness (`FaithfulSMul`) on `X → ℝ` for both `LocalAffine X`
   and `LocalNonlinear X`, while proving that a single image does NOT uniquely
   identify the applied transformation (Stage F4).
-/

namespace LocalAffine

section Support

variable {X : Type*}

/-- The support of a local affine transformation: pixels where `g` acts nontrivially. -/
def support (g : LocalAffine X) : Set X :=
  { x | g.scale x ≠ 1 ∨ g.bias x ≠ 0 }

lemma mem_support_iff (g : LocalAffine X) (x : X) :
    x ∈ support g ↔ g.scale x ≠ 1 ∨ g.bias x ≠ 0 := Iff.rfl

lemma not_mem_support_iff (g : LocalAffine X) (x : X) :
    x ∉ support g ↔ g.scale x = 1 ∧ g.bias x = 0 := by
  simp [support, not_or]

theorem support_one : support (1 : LocalAffine X) = ∅ := by
  ext x
  simp [support]

theorem support_mul_subset (g₁ g₂ : LocalAffine X) :
    support (g₁ * g₂) ⊆ support g₁ ∪ support g₂ := by
  intro x hx
  by_contra h
  simp only [Set.mem_union, not_or, not_mem_support_iff] at h
  obtain ⟨⟨hs1, hb1⟩, ⟨hs2, hb2⟩⟩ := h
  simp only [mem_support_iff, mul_scale, mul_bias, hs1, hs2, hb1, hb2,
    mul_one, mul_zero, add_zero, ne_eq, not_true_eq_false, or_self] at hx

theorem support_inv (g : LocalAffine X) :
    support g⁻¹ = support g := by
  ext x
  have hne : g.scale x ≠ 0 := ne_of_gt (g.scale_pos x)
  simp only [mem_support_iff, inv_scale, inv_bias, ne_eq]
  constructor
  · rintro (hs | hb)
    · left
      intro h
      apply hs
      simp [h]
    · right
      intro h
      apply hb
      simp [h]
  · rintro (hs | hb)
    · left
      intro h
      apply hs
      exact inv_eq_one.mp h
    · right
      intro h
      apply hb
      have h1 : -g.bias x = 0 := (div_eq_zero_iff.mp h).resolve_right hne
      linarith

/-- Transformations supported in a fixed region `S : Set X` form a `Subgroup`. -/
noncomputable def regionSubgroup (S : Set X) : Subgroup (LocalAffine X) where
  carrier := { g | support g ⊆ S }
  one_mem' := by simp [support_one]
  mul_mem' {g₁ g₂} h₁ h₂ :=
    Set.Subset.trans (support_mul_subset g₁ g₂) (Set.union_subset h₁ h₂)
  inv_mem' {g} hg := by simpa [support_inv] using hg

/-- Finitely supported local affine transformations form a `Subgroup`. -/
noncomputable def finiteSupportSubgroup (X : Type*) : Subgroup (LocalAffine X) where
  carrier := { g | (support g).Finite }
  one_mem' := by simp [support_one]
  mul_mem' {g₁ g₂} h₁ h₂ := (h₁.union h₂).subset (support_mul_subset g₁ g₂)
  inv_mem' {g} hg := by simpa [support_inv] using hg

/-- Disjointly supported local affine transformations commute (Stage F5). -/
theorem commute_of_disjoint_support {g₁ g₂ : LocalAffine X}
    (hdisj : Disjoint (support g₁) (support g₂)) :
    g₁ * g₂ = g₂ * g₁ := by
  ext x
  · simp only [mul_scale]
    ring
  · simp only [mul_bias]
    by_cases h1 : x ∈ support g₁
    · have h2 : x ∉ support g₂ := Set.disjoint_left.mp hdisj h1
      rw [not_mem_support_iff] at h2
      rw [h2.1, h2.2]
      ring
    · rw [not_mem_support_iff] at h1
      rw [h1.1, h1.2]
      ring

end Support

section Faithfulness

variable {X : Type*}

/-- The action of `LocalAffine X` on the full image space `X → ℝ` is faithful
(Stage F4): if `g • I = h • I` for all `I`, then `g = h`. -/
instance : FaithfulSMul (LocalAffine X) (X → ℝ) where
  eq_of_smul_eq_smul {g₁ g₂} h := by
    have h0 := congrFun (h (fun _ => 0))
    have h1 := congrFun (h (fun _ => 1))
    ext x
    · have hx0 := h0 x
      have hx1 := h1 x
      simp only [smul_def, act_apply, mul_zero, zero_add, mul_one] at hx0 hx1
      linarith
    · have hx0 := h0 x
      simp only [smul_def, act_apply, mul_zero, zero_add] at hx0
      exact hx0

/-- However, a SINGLE image `I : X → ℝ` NEVER uniquely identifies the applied
`LocalAffine X` transformation (when `X` is nonempty): there is a nontrivial
transformation `g ≠ 1` such that `g • I = I`. -/
theorem single_image_not_identifiable [Nonempty X] (I : X → ℝ) :
    ∃ g : LocalAffine X, g ≠ 1 ∧ g • I = I := by
  let x₀ : X := Classical.arbitrary X
  let g : LocalAffine X :=
    { scale := fun _ => 2
      bias := fun x => -(I x)
      scale_pos := fun _ => by norm_num }
  refine ⟨g, ?_, ?_⟩
  · intro heq
    have hs : g.scale x₀ = (1 : LocalAffine X).scale x₀ := congrFun (congrArg scale heq) x₀
    norm_num [g] at hs
  · ext x
    simp only [smul_def, act_apply, g]
    ring

end Faithfulness

end LocalAffine

namespace LocalNonlinear

variable {X : Type*}

/-- The action of `LocalNonlinear X` on the full image space `X → ℝ` is faithful. -/
instance : FaithfulSMul (LocalNonlinear X) (X → ℝ) where
  eq_of_smul_eq_smul {h₁ h₂} heq := by
    ext x y
    have hy := congrFun (heq (fun _ => y)) x
    simpa [smul_def, act_apply] using hy

end LocalNonlinear
