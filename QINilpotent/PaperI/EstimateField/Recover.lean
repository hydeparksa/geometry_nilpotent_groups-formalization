module

public import QINilpotent.PaperI.EstimateField.Support
public import QINilpotent.PaperI.EstimateFlux.Horizontal

/-! Recover an estimate on the unknown from estimates on all words of
right derivatives of a fixed length. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [MeasurableSpace L]
    {P : (ℕ → Ω → ℝ) → Prop} {ν : Measure L} {m n : ℕ} {u : Family e μ}
    [FiniteDimensional ℝ L] [BorelSpace L] [IsAddHaarMeasure ν]
    {ι : Type*}

open OrthogonalAction

variable (C : Costs P)
include C

theorem High.reflected (h : High P ν u) : High P ν (act μ reflect u) := by
  obtain ⟨m,hm⟩ := h
  refine ⟨m,hm.transport C fun K hK => ⟨_,hK.image continuous_neg,
    fun b => ⟨b,1,zero_lt_one,fun φ hs hc ha => ?_⟩⟩⟩
  exact ⟨_,hs.reflect,hc.reflect,ha.reflect,fun _ => rfl⟩

variable (H : Stratified e δ i c) (v : Basis ι ℝ V)

theorem High.of_right
    (h : ∀ j, High P ν (act μ (OrthogonalAction.diff (stratifiedLaw H) (i (v j))) u)) :
    High P ν u := by
  have t : High P ν (act μ reflect u) := by
    apply High.of_generators H C v
    intro j
    have eq : D (stratifiedLaw H) (i (v j)) (act μ reflect u) =
        -(act μ reflect (act μ (OrthogonalAction.diff (stratifiedLaw H) (i (v j))) u)) := by
      refine funext fun n => LinearMap.ext fun φ => ?_
      rw [D_apply,act_apply,Pi.neg_apply,LinearMap.neg_apply,act_apply,act_apply,
        OrthogonalAction.diff,LinearMap.comp_apply,LinearMap.comp_apply,reflect_twice]
    rw [eq]
    exact ((h j).reflected C).neg C
  have eq : act μ reflect (act μ reflect u) = u := by
    refine funext fun n => LinearMap.ext fun φ => ?_
    rw [act_apply,act_apply,reflect_twice]
  rw [← eq]
  exact t.reflected C

theorem High.of_right_words
    (h : ∀ w : List ι, w.length = m →
      High P ν (act μ (rightK (stratifiedLaw H) (i ∘ v) w) u)) :
    High P ν u := by
  induction m with
  | zero => exact h [] rfl
  | succ m ih =>
    apply ih
    intro w hw
    apply High.of_right C H v
    intro j
    have t := h (w++[j]) (by simp [hw])
    rw [rightK_snoc,act_mul,mul_apply_eq_comp] at t
    exact t

end QINilpotent.PaperI.Estimates
