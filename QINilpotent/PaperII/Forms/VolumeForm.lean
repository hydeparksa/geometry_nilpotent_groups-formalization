module

public import QINilpotent.PaperII.Forms.Contraction
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Topology.Instances.Matrix

/-! The volume form normalised by a basis. For a top degree form
pullback is multiplication by the signed determinant. Inserting a
vector in its first slot gives the forms used for the cofactor. -/
@[expose] public section
namespace QINilpotent.PaperII.Forms
open Module Filter Topology Weak
open scoped ContDiff
open ContinuousAlternatingMap

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] {n : ℕ}
    [FiniteDimensional ℝ L]

noncomputable def volumeForm (u : Basis (Fin n) ℝ L) : Form L n := by
  have hc : Continuous u.det := by
    change Continuous (fun v => (u.toMatrix v).det)
    exact (continuous_matrix fun j k => (u.coord j).continuous_of_finiteDimensional.comp
      (continuous_apply k)).matrix_det
  exact { u.det with cont := hc }

theorem volume_apply (u : Basis (Fin n) ℝ L) (v : Fin n → L) :
    volumeForm u v = u.det v := rfl

theorem volume_self (u : Basis (Fin n) ℝ L) : volumeForm u u = 1 := u.det_self

theorem top_eq (u : Basis (Fin n) ℝ L) (Ω : Form L n) : Ω = Ω u • volumeForm u :=
  toAlternatingMap_injective (Ω.toAlternatingMap.eq_smul_basis_det u)

theorem top_pull (u : Basis (Fin n) ℝ L) (Ω : Form L n) (A : L →L[ℝ] L) :
    Ω.compContinuousLinearMap A = A.det • Ω := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [top_eq u Ω,compContinuousLinearMap_apply,smul_apply,smul_apply,smul_apply,
    volume_apply,volume_apply]
  change Ω u * u.det (A.toLinearMap ∘ v) = A.toLinearMap.det * (Ω u * u.det v)
  rw [u.det_comp,mul_left_comm]

noncomputable def interior (u : Basis (Fin (n+1)) ℝ L) (Y : L) : Form L n :=
  (volumeForm u).curryLeft Y

theorem interior_apply (u : Basis (Fin (n+1)) ℝ L) (Y : L) (v : Fin n → L) :
    interior u Y v = u.det (Matrix.vecCons Y v) := rfl

theorem interior_pull (u : Basis (Fin (n+1)) ℝ L) (Y : L) (A : L →L[ℝ] L) :
    (interior u (A Y)).compContinuousLinearMap A = A.det • interior u Y := by
  apply ContinuousAlternatingMap.ext
  intro v
  change u.det (Matrix.vecCons (A Y) (A ∘ v)) = A.toLinearMap.det * u.det (Matrix.vecCons Y v)
  rw [← u.det_comp]
  congr 1
  funext j
  cases j using Fin.cases <;> simp

end QINilpotent.PaperII.Forms
