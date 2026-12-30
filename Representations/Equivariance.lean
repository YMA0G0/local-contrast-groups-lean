import Mathlib.Algebra.Group.Action.Defs
import Representations.Definitions

/-!
# Stage D: Equivariant Feature Extractors

Formalizes equivariant feature extractors `F : ℐ → V` with respect to a group
action on `ℐ` and a representation `ρ : G →* Equiv.Perm V`, proves basic
consequences (identity, composition, inverse), and establishes the
stabilizer-fixed-point obstruction to nontrivial existence.
-/

namespace ContrastRep

section Equivariance

variable {G ℐ V : Type*} [Group G] [MulAction G ℐ]

/-- Predicate asserting that `F : ℐ → V` is `G`-equivariant with respect to `ρ`. -/
def IsEquivariant (ρ : FeatureRep G V) (F : ℐ → V) : Prop :=
  ∀ (g : G) (I : ℐ), F (g • I) = ρ g (F I)

/-- Bundled equivariant feature extractor `F : ℐ → V`. -/
structure EquivariantExtractor (ρ : FeatureRep G V) (ℐ : Type*) [MulAction G ℐ] where
  toFun : ℐ → V
  equivariant' : ∀ (g : G) (I : ℐ), toFun (g • I) = ρ g (toFun I)

instance (ρ : FeatureRep G V) : CoeFun (EquivariantExtractor ρ ℐ) (fun _ => ℐ → V) :=
  ⟨EquivariantExtractor.toFun⟩

/-- Equivariance under identity action. -/
theorem equivariant_one {ρ : FeatureRep G V} {F : ℐ → V}
    (hF : IsEquivariant ρ F) (I : ℐ) :
    F ((1 : G) • I) = F I := by
  rw [hF 1 I, rep_one]

/-- Equivariance under composed actions. -/
theorem equivariant_mul {ρ : FeatureRep G V} {F : ℐ → V}
    (hF : IsEquivariant ρ F) (g h : G) (I : ℐ) :
    F ((g * h) • I) = ρ g (ρ h (F I)) := by
  rw [hF (g * h) I, rep_mul]

/-- Equivariance under inverse actions. -/
theorem equivariant_inv {ρ : FeatureRep G V} {F : ℐ → V}
    (hF : IsEquivariant ρ F) (g : G) (I : ℐ) :
    F (g⁻¹ • I) = (ρ g)⁻¹ (F I) := by
  rw [hF g⁻¹ I, rep_inv]

/-- Equivalence `F (g • I) = v ↔ F I = (ρ g)⁻¹ v`. -/
theorem equivariant_smul_eq_iff {ρ : FeatureRep G V} {F : ℐ → V}
    (hF : IsEquivariant ρ F) (g : G) (I : ℐ) (v : V) :
    F (g • I) = v ↔ F I = (ρ g)⁻¹ v := by
  rw [hF g I]
  constructor
  · intro h
    rw [← h]
    simp
  · intro h
    rw [h]
    simp

/-- Trivial (constant) extractor is equivariant for the trivial representation `1`. -/
theorem trivial_extractor_equivariant (v₀ : V) :
    IsEquivariant (1 : FeatureRep G V) (fun _ : ℐ => v₀) := by
  intro g I
  simp

/-- **Stabilizer Obstruction Theorem**: If `F` is `ρ`-equivariant and `g` stabilizes
image `I` (`g • I = I`), then `ρ g` must fix `F I` (`ρ g (F I) = F I`). -/
theorem stabilizer_obstruction {ρ : FeatureRep G V} {F : ℐ → V}
    (hF : IsEquivariant ρ F) {g : G} {I : ℐ} (hstab : g • I = I) :
    ρ g (F I) = F I := by
  rw [← hF g I, hstab]

/-- **Non-existence Theorem**: If there exist `g : G` and `I : ℐ` such that
`g • I = I` while `ρ g` has no fixed points on `V`, then NO `ρ`-equivariant
feature extractor `ℐ → V` exists. -/
theorem no_equivariant_extractor_of_fixed_image_free_rep
    {ρ : FeatureRep G V} {g : G} {I : ℐ}
    (hstab : g • I = I) (hfree : ∀ v : V, ρ g v ≠ v) :
    ¬ ∃ F : ℐ → V, IsEquivariant ρ F := by
  rintro ⟨F, hF⟩
  exact hfree (F I) (stabilizer_obstruction hF hstab)

end Equivariance

end ContrastRep
