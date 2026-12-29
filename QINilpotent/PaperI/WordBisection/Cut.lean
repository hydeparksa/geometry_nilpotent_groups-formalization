module

public import QINilpotent.PaperI.WordBisection.Division

/-! A word can be cut at any prescribed length, including at the endpoints. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Filter Topology MeasureTheory
open scoped NNReal ContDiff Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]

theorem divide_at (w : List V) (r : ℝ) (hr : 0 ≤ r) (le : r ≤ wordCost w) :
    ∃ a b, Division H w a b ∧ wordCost a = r ∧ wordCost b = wordCost w - r := by
  induction w with
  | nil =>
    have he := le_antisymm le hr
    refine ⟨[],[],⟨by simp [wordPoint],by intros; simp [travel]⟩,he.symm,?_⟩
    rw [he,sub_self]
    rfl
  | cons v w ih =>
    rw [wordCost] at le
    rcases le_or_gt r (wordCost w) with h | h
    · obtain ⟨a,b,e,l,s⟩ := ih h
      exact ⟨a,v :: b,e.extend _,l,by rw [wordCost,wordCost,s]; ring⟩
    · have hp : 0 < ‖v‖ := by linarith
      let t := (r - wordCost w) / ‖v‖
      have ht : 0 ≤ t := div_nonneg (by linarith) hp.le
      have ht' : t ≤ 1 := (div_le_one hp).mpr (by linarith)
      have he : t * ‖v‖ = r - wordCost w := div_mul_cancel₀ _ hp.ne'
      refine ⟨_,_,divide_letter H w v t,?_,?_⟩
      · rw [wordCost,norm_smul,Real.norm_of_nonneg ht,he,add_sub_cancel]
      · rw [wordCost,wordCost,wordCost,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht')]
        linarith

theorem divide_half (w : List V) :
    ∃ a b, Division H w a b ∧ wordCost a = wordCost w / 2 ∧ wordCost b = wordCost w / 2 := by
  obtain ⟨a,b,h,l,r⟩ := divide_at H w (wordCost w / 2) (by linarith [cost_nonneg w])
    (by linarith [cost_nonneg w])
  exact ⟨a,b,h,l,by rw [r]; ring⟩

end QINilpotent.PaperI.Geometry
