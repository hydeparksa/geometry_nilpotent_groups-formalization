module

public import QINilpotent.PaperII.Euler.Horizontal

/-! For a rotation plane the bracket of a basis is invariant.
This proves the final sufficient condition in red:euler. -/
@[expose] public section
namespace QINilpotent.PaperII.Euler
open Module Filter Topology Set Metric Forms Homology MeasureTheory Measure
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {n j : ℕ}
    {C : Type*} [Group C] [TopologicalSpace C] {A : LinearAction C L}
    [MeasurableSpace C] [BorelSpace C] [IsTopologicalGroup C] [CompactSpace C]
    (μ : Measure C) [IsHaarMeasure μ] [IsProbabilityMeasure μ]

def Noncommuting (e : ExpChart G L) (i : V →ₗ[ℝ] L) : Prop :=
  ∀ x y, LinearIndependent ℝ ![x,y] → e.ad (i x) (i y) ≠ 0

omit [IsProbabilityMeasure μ] in
include μ in
theorem Graded.has_fixed_vector (h : Graded e D A) (H : Stratified e D i c)
    (hd : 2 ≤ finrank ℝ V) (hb : Noncommuting e i) (k : C) :
    ∃ v : L, v ≠ 0 ∧ A.act k v = v := by
  let U := h.horizontal H
  have act (x : V) : A.act k (i x) = i (U.act k x) := (h.horizontal_apply H _ _).symm
  by_cases f : ∃ x : V, x ≠ 0 ∧ U.act k x = x
  · obtain ⟨x,hx,hk⟩ := f
    exact ⟨i x,(map_ne_zero_iff i H.injective).mpr hx,by rw [act,hk]⟩
  push Not at f
  have su : Function.Surjective (U.act k).toLinearMap := by
    intro x
    refine ⟨U.act k⁻¹ x,?_⟩
    change (U.act k * U.act k⁻¹) x = x
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  rcases rotation_or_negation (U.metric μ) (U.act k).toLinearMap (U.isometry μ k) su f with
    ⟨x,t,hx,hk⟩ | neg
  · change U.act k (U.act k x) = t • U.act k x - x at hk
    refine ⟨e.ad (i (U.act k x)) (i x),hb _ _ hx,?_⟩
    rw [h.lie,act,act,hk,map_sub,map_smul,map_sub e.ad,map_smul e.ad,
      _root_.sub_apply,_root_.smul_apply,
      ExpChart.ad_self H.smooth,smul_zero,zero_sub,ExpChart.ad_skew H.smooth (i x),neg_neg]
  · change ∀ x : V, U.act k x = -x at neg
    obtain ⟨x,y,hxy⟩ := independent_pair hd
    refine ⟨e.ad (i x) (i y),hb _ _ hxy,?_⟩
    rw [h.lie,act,act,neg,neg,map_neg i,map_neg i,map_neg e.ad,_root_.neg_apply,map_neg,neg_neg]

include μ in
theorem bracket_test (H : Stratified e D i c) (h : Graded e D A)
    (hd : 2 ≤ finrank ℝ V) (hb : Noncommuting e i) : FixedCycle H A :=
  fixed_vector_test μ H h (h.has_fixed_vector μ H hd hb)

end QINilpotent.PaperII.Euler
