module

public import QINilpotent.PaperII.Envelope.Components

/-! View a bilinear map as a linear functional on endomorphisms
by contraction with the metric. -/
@[expose] public section
namespace QINilpotent.PaperII.Envelope
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open FaceOrbit Wall

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {E F : Submodule ℝ V} {P R Z : V →L[ℝ] V}
    {L : Type*} [AddCommGroup L] [Module ℝ L]
    {φ : (V →L[ℝ] V) →ₗ[ℝ] L} {n : ℕ} {u v w : List (V →L[ℝ] V)}

noncomputable def contract (f : V →ₗ[ℝ] V →ₗ[ℝ] L) : (V →L[ℝ] V) →ₗ[ℝ] L :=
  let b := stdOrthonormalBasis ℝ V
  ∑ j, (f.flip (b j)).comp (ContinuousLinearMap.apply ℝ V (b j)).toLinearMap

theorem formula (f : V →ₗ[ℝ] V →ₗ[ℝ] L) (A : V →L[ℝ] V) :
    let b := stdOrthonormalBasis ℝ V
    contract f A = ∑ j, f (A (b j)) (b j) := by
  intro b
  simp only [contract,LinearMap.sum_apply]
  rfl

theorem transpose (f : V →ₗ[ℝ] V →ₗ[ℝ] L) (A B : V →L[ℝ] V) :
    let b := stdOrthonormalBasis ℝ V
    contract f (A * B†) = ∑ j, f (A (b j)) (B (b j)) := by
  intro b
  rw [formula]
  change ∑ j, f (A ((B†) (b j))) (b j) = _
  calc
    _ = ∑ j, ∑ k, ⟪b j,B (b k)⟫ • f (A (b k)) (b j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← b.sum_repr ((B†) (b j)),map_sum,map_sum,LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul,map_smul,LinearMap.smul_apply,OrthonormalBasis.repr_apply_apply,
        real_inner_comm,ContinuousLinearMap.adjoint_inner_left]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      conv_rhs => rw [← b.sum_repr (B (b j)),map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul,OrthonormalBasis.repr_apply_apply]

theorem rank_one (f : V →ₗ[ℝ] V →ₗ[ℝ] L) (x y : V)
    (h : ∀ v, A v = ⟪x,v⟫ • y) : contract f A = f y x := by
  let b := stdOrthonormalBasis ℝ V
  rw [formula]
  conv_rhs => rw [← b.sum_repr x,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [h,map_smul,LinearMap.smul_apply,map_smul,OrthonormalBasis.repr_apply_apply,real_inner_comm]

end QINilpotent.PaperII.Envelope
