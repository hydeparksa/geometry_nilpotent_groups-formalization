module

public import QINilpotent.PaperI.CutGraph.Graph

/-! Every linear identity on smooth test vectors extends to the full first derivative graph. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology MeasureTheory Measure PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E}
namespace Action
variable {x : E} {d : L →ₗ[ℝ] E}
variable [CompleteSpace E] [FiniteDimensional ℝ L]

theorem Graph.extend (hS : S.Strong) (law : smoothLaw e) (h : S.Graph e x d)
    {ι : Type*} (I : Finset ι) (z : ι → E) (a : ι → L) (y : E)
    (test : ∀ u, S.Smooth e u → ∑ i ∈ I, ⟪z i,S.D e (a i) u⟫ = ⟪y,u⟫) :
    ∑ i ∈ I, ⟪z i,d (a i)⟫ = ⟪y,x⟫ := by
  let _ := e.exp.t2Space
  let _ := e.exp.locallyCompactSpace_iff.mp inferInstance
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := haar
  let F (i : ι) : C(G,ℝ) :=
    ⟨fun g => ⟪z i,S.moved e d (a i) g⟫, continuous_const.inner (hS.moved_cont (a i))⟩
  let H : C(G,ℝ) := ⟨fun g => ⟪y,S.T g x⟫, continuous_const.inner (hS x)⟩
  have he : ∑ i ∈ I, F i = H := by
    apply regular_injective μ (e := e)
    rw [_root_.map_sum]
    apply LinearMap.ext
    intro φ
    rw [LinearMap.sum_apply]
    have hk := test _ (smooth_avg μ hS φ x law)
    simp_rw [h.pair_avg μ hS law φ,avg_inner μ hS φ] at hk
    simpa only [regular_apply,F,H,ContinuousMap.coe_mk,Complex.ofReal_sum] using
      congrArg Complex.ofReal hk
  have hh := DFunLike.congr_fun he 1
  simpa only [sum_apply,F,H,ContinuousMap.coe_mk,moved,inv_one,e.Ad_one,S.one]
    using hh

theorem Graph.two (hS : S.Strong) (law : smoothLaw e) (h : S.Graph e x d) (a b : L)
    (y z w : E) (test : ∀ u, S.Smooth e u → ⟪y,S.D e a u⟫ - ⟪z,S.D e b u⟫ = ⟪w,u⟫) :
    ⟪y,d a⟫ - ⟪z,d b⟫ = ⟪w,x⟫ := by
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,inner_neg_left,
    ← sub_eq_add_neg] using
    h.extend hS law Finset.univ ![y,-z] ![a,b] w (fun u hu => by
      simpa [Fin.sum_univ_two,inner_neg_left,sub_eq_add_neg] using test u hu)

end Action

end QINilpotent.PaperI.Cuts
