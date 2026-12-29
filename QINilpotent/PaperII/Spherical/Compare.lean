module

public import QINilpotent.PaperII.Spherical.Opposite

/-! Identification with the contragredient module, normalised at the two ends of the string. -/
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

noncomputable def twisting (J : V →L[ℝ] V) : Submodule ℝ (V →L[ℝ] V) where
  carrier := {A | ∀ v, J (A v) = -(A†) (J v)}
  zero_mem' := fun v => by simp
  add_mem' := by
    intro A B a b v
    rw [add_apply,map_add,a,b,map_add,add_apply,neg_add]
  smul_mem' := by
    intro t A a v
    rw [smul_apply,map_smul,a,adj_smul,smul_apply,smul_neg]

theorem twisting_closed (J : V →L[ℝ] V) : BracketClosed (twisting J) := by
  intro A B a b v
  change ∀ v, J (A v) = -(A†) (J v) at a
  change ∀ v, J (B v) = -(B†) (J v) at b
  rw [br_adj,br_eq,br_eq,sub_apply,sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    mul_apply_eq_comp,mul_apply_eq_comp,map_sub,a,b,b,a,map_neg,neg_neg,map_neg,neg_neg,neg_sub]

def Contrary (M : Subgroup (V ≃ₗ[ℝ] V)) (J : V →L[ℝ] V) : Prop :=
  ∀ A ∈ derived (alg M), ∀ v, J (A v) = -(A†) (J v)

theorem Context.contrary (d : Context M Y μ α x) (m : y ∈ hSpace T (mirror α μ)) :
    ∃ J : V →L[ℝ] V, J x = y ∧ Contrary M J := by
  obtain ⟨f,h⟩ := Images.compare d.source.peak_highest (d.opposite_positive m) d.source.peak_spans
  refine ⟨f.toContinuousLinearMap,h.top,?_⟩
  suffices derived (alg M) ≤ twisting f.toContinuousLinearMap from fun _ a => this a
  apply d.source.generate (twisting_closed _)
  intro i
  refine ⟨h.lower i,?_⟩
  intro v
  rw [ContinuousLinearMap.adjoint_adjoint]
  exact h.raise i v

end QINilpotent.PaperII.Spherical
