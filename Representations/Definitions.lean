import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.GroupTheory.Perm.Basic
import LocalAffine.ImageAction
import LocalNonlinear.Group

/-!
# Stage C & D: Group Actions on Image Space and Feature Space Representations

Formalizes:
1. The distinction between fiberwise intensity actions (`act g I x = g_x (I x)`)
   and geometric coordinate actions (`geomAct σ I x = I (σ⁻¹ x)` for `σ : Equiv.Perm X`).
2. Generic group representations `ρ : G →* Equiv.Perm V` into feature-space
   automorphisms, proving the representation laws (`ρ 1 = 1`, `ρ (g * h) = ρ g * ρ h`,
   `ρ g⁻¹ = (ρ g)⁻¹`).
-/

namespace ContrastRep

section GeometricVsIntensity

variable {X : Type*}

/-- Geometric coordinate transformation on image space `X → ℝ` induced by a
spatial bijection `σ : Equiv.Perm X` (warping coordinates, preserving intensities). -/
def geomAct (σ : Equiv.Perm X) (I : X → ℝ) : X → ℝ :=
  fun x => I (σ⁻¹ x)

@[simp]
lemma geomAct_apply (σ : Equiv.Perm X) (I : X → ℝ) (x : X) :
    geomAct σ I x = I (σ⁻¹ x) := rfl

/-- Geometric coordinate actions form a `MulAction (Equiv.Perm X) (X → ℝ)`. -/
theorem geomAct_one (I : X → ℝ) : geomAct 1 I = I := by
  ext x
  simp

theorem geomAct_mul (σ τ : Equiv.Perm X) (I : X → ℝ) :
    geomAct (σ * τ) I = geomAct σ (geomAct τ I) := by
  ext x
  simp [Equiv.Perm.mul_apply]

/-- Semidirect interaction between geometric coordinate warps and local nonlinear
intensity transformations: warping after a local intensity transform equals applying
the warped intensity transform after the geometric warp. -/
theorem geomAct_localNonlinear_comm (σ : Equiv.Perm X) (h : LocalNonlinear X) (I : X → ℝ) :
    geomAct σ (h • I) = (fun x => h (σ⁻¹ x)) • geomAct σ I := by
  ext x
  simp [geomAct, LocalNonlinear.smul_def, LocalNonlinear.act]

/-- Global (spatially constant) contrast transformations commute with all geometric
coordinate transformations. -/
theorem geomAct_globalNonlinear_comm (σ : Equiv.Perm X) (φ : ContrastOrderIso) (I : X → ℝ) :
    geomAct σ ((fun _ : X => φ) • I) = (fun _ : X => φ) • geomAct σ I :=
  geomAct_localNonlinear_comm σ (fun _ => φ) I

end GeometricVsIntensity

section Representation

variable {G : Type*} [Group G] {V : Type*}

/-- A representation of a group `G` on an abstract feature space `V` is a
group homomorphism `ρ : G →* Equiv.Perm V`. -/
abbrev FeatureRep (G : Type*) [Group G] (V : Type*) := G →* Equiv.Perm V

/-- Representation identity law: `ρ 1` is the identity automorphism on `V`. -/
theorem rep_one (ρ : FeatureRep G V) (v : V) : ρ 1 v = v := by
  simp

/-- Representation composition law: `ρ (g * h) v = ρ g (ρ h v)`. -/
theorem rep_mul (ρ : FeatureRep G V) (g h : G) (v : V) :
    ρ (g * h) v = ρ g (ρ h v) := by
  simp [Equiv.Perm.mul_apply]

/-- Representation inverse law: `ρ g⁻¹ = (ρ g)⁻¹`. -/
theorem rep_inv (ρ : FeatureRep G V) (g : G) :
    ρ g⁻¹ = (ρ g)⁻¹ :=
  map_inv ρ g

/-- Specialization of `FeatureRep` to `LocalAffine X`. -/
abbrev LocalAffineRep (X V : Type*) := FeatureRep (LocalAffine X) V

/-- Specialization of `FeatureRep` to `LocalNonlinear X`. -/
abbrev LocalNonlinearRep (X V : Type*) := FeatureRep (LocalNonlinear X) V

end Representation

end ContrastRep
