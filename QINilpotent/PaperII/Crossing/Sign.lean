module

public import QINilpotent.PaperII.Crossing.Packing

/-! On a positive compact subset the speed can be taken bounded,
measurable and of constant sign. The zero sign is retained. -/
@[expose] public section
namespace QINilpotent.PaperII.Crossing
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Swept



noncomputable def sign (a : ℝ) := a / |a|

theorem sign_pos {a : ℝ} (p : 0 < a) : sign a = 1 := by rw [sign,abs_of_pos p,div_self p.ne']

theorem sign_neg {a : ℝ} (p : a < 0) : sign a = -1 := by
  rw [sign,abs_of_neg p,div_neg,div_self p.ne]

theorem sign_zero {a : ℝ} : sign a = 0 ↔ a = 0 := by simp [sign]

theorem sign_abs (a : ℝ) : sign a * |a| = a := by
  by_cases n : a = 0
  · rw [n,abs_zero,mul_zero]
  exact div_mul_cancel₀ _ (abs_ne_zero.mpr n)

theorem signs : (range sign).Countable := by
  have t : ({0,1,-1} : Set ℝ).Finite := by simp
  refine t.countable.mono ?_
  rintro _ ⟨x,rfl⟩
  rcases lt_trichotomy x 0 with p|rfl|p
  · simp [sign_neg p]
  · simp [sign]
  · simp [sign_pos p]

theorem constant_sign {G : Type*} [MetricSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [InnerRegular μ] {K : Set G} (m : MeasurableSet K) (n : 0 < μ K)
    {g : G → ℝ} (a : AEMeasurable g μ) :
    ∃ C ⊆ K, IsCompact C ∧ 0 < μ C ∧ ∃ (d : ℝ) (b : G → ℝ) (M : ℝ), Measurable b ∧
      ∀ x ∈ C, b x = g x ∧ ‖b x‖ ≤ M ∧ sign (g x) = d := by
  let b := a.mk g
  have w : Measurable b := a.measurable_mk
  obtain ⟨S,u,k,p,q⟩ := keep (p := fun x => b x = g x) m n (a.ae_eq_mk.symm.mono fun _ h _ => h)
  have : Countable (range sign) := signs.to_subtype
  let P (i : ℕ × range sign) (x : G) := ‖b x‖ ≤ i.1 ∧ sign (b x) = i.2.val
  have t : ∀ᵐ x ∂μ, x ∈ S → ∃ i, P i x := by
    filter_upwards with x _
    obtain ⟨j,h⟩ := exists_nat_ge ‖b x‖
    exact ⟨(j,⟨_,mem_range_self (b x)⟩),h,rfl⟩
  obtain ⟨i,C,h,c,r,y⟩ := select p t (fun i => k.measurableSet.inter
    ((measurableSet_le w.norm measurable_const).inter
      (measurableSet_eq_fun (w.div (continuous_abs.measurable.comp w)) measurable_const)))
  exact ⟨C,h.trans u,c,r,i.2,b,i.1,w,fun x l => ⟨q x (h l),(y x l).1,by
    rw [← q x (h l)]; exact (y x l).2⟩⟩

end QINilpotent.PaperII.Crossing
