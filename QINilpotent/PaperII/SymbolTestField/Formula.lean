module

public import QINilpotent.PaperII.SymbolTestField.Operators

/-! The differential in a fixed, possibly transformed, homogeneous frame. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L}

namespace Frame
variable (f : Frame H Y μ)

theorem alternate (A : L →L[ℝ] L) (u : L →L[ℝ] Form L n) (B : Chain L (n+1)) :
    pushChain A _ B (alt u) =
      ∑ k, pushChain A _ (cap (f.dual k) _ B) (u (A (f.basis k))) := by
  have t : (alt u).compContinuousLinearMap A =
      ∑ k, wedge (f.dual k) ((u (A (f.basis k))).compContinuousLinearMap A) := by
    apply ContinuousAlternatingMap.ext
    intro v
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,alt,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    rw [show (∑ k, wedge (f.dual k) ((u (A (f.basis k))).compContinuousLinearMap A)) v =
        ∑ k, wedge (f.dual k) ((u (A (f.basis k))).compContinuousLinearMap A) v from
        map_sum (simple v) _ _]
    simp only [Forms.wedge_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.smul_sum]
    congr 1
    have d := congrArg (fun x => simple (j.removeNth (A ∘ v)) (u (A x)))
      (f.basis.sum_repr (v j))
    simp only [map_sum,map_smul] at d
    exact d.symm
  rw [Homology.push_apply,t,map_sum]
  rfl

theorem formula (m : Realises H a A) {θ : G → Form L n} (h : smooth e θ)
    (B : Chain L (n+1)) (x : G) :
    pushChain A _ B (exterior e θ x) =
      pushChain A _ (boundaryMap H _ B) (θ x) +
        ∑ k, pushChain A _ (cap (f.dual k) _ B) (field e (A (f.basis k)) θ x) := by
  rw [Forms.split H h,map_add,add_comm,← boundary_natural m,boundary_apply,f.alternate]
  rfl

end Frame

end SymbolTest

end QINilpotent.PaperII
