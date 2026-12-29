module

public import QINilpotent.PaperII.Spherical.Compare
public import QINilpotent.PaperII.ShortCasimir.Scalar

/-! A product of two contragredient identifications is scalar. Even strings determine the sign. -/
@[expose] public section
namespace QINilpotent.PaperII.Spherical
open Module Set
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss
open Images

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Z J J' K : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {t s : ℝ}

namespace Contrary
variable (h : Contrary M J)
include h

theorem adj : Contrary M (J†) := by
  intro X a v
  have b : J * X = -(X† * J) := ContinuousLinearMap.ext (h X a)
  have e := congrArg (fun A : V →L[ℝ] V => A†) b
  simp only [map_neg,adj_mul,ContinuousLinearMap.adjoint_adjoint] at e
  have g : J† * X = -(X† * J†) := by rw [e,neg_neg]
  exact DFunLike.congr_fun g v

theorem scalar (d : Context M Y μ α x) (g : Contrary M J') :
    ∃ t : ℝ, J' * J = t • 1 := by
  apply d.scalar_commutant
  intro X a
  rw [br_eq,sub_eq_zero]
  ext v
  change X (J' (J v)) = J' (J (X v))
  rw [h _ a,map_neg,g _ ((stable_alg d.closed d.polar).derived_stable a),
    ContinuousLinearMap.adjoint_adjoint,neg_neg]

theorem power (a : X ∈ derived (alg M)) (v w : V) (n : ℕ) :
    ⟪v,J ((X^n) w)⟫ = (-1:ℝ)^n * ⟪(X^n) v,J w⟫ := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,h _ a,inner_neg_right,
      ContinuousLinearMap.adjoint_inner_right,ih,← pow_succ',pow_succ X n,
      mul_apply_eq_comp,pow_succ]
    ring

end Contrary

end QINilpotent.PaperII.Spherical
