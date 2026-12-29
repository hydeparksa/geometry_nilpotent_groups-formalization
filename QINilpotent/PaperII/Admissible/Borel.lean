module

public import QINilpotent.PaperII.Admissible.Rules

/-! From smooth multipliers to Borel sets. Open sets are supports
of smooth non-negative functions, so bounded convergence suffices. -/
@[expose] public section
namespace QINilpotent.PaperII.Admissible
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff

variable {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure A} {r : A → ℝ} {u : A → E} {s : Set E}

def Annihilates (μ : Measure A) (u : A → E) (r : A → ℝ) : Prop :=
  ∀ f : E → ℝ, ContDiff ℝ ∞ f → (∫ x, f (u x) * r x ∂μ) = 0

theorem Annihilates.on_open (h : Annihilates μ u r) (m : Measurable u) (a : Integrable r μ)
    (o : IsOpen s) : (∫ x in u ⁻¹' s, r x ∂μ) = 0 := by
  obtain ⟨f,sf,cf,rf⟩ := o.exists_contDiff_support_eq (n := ⊤)
  let p (n : ℕ) (y : E) := 1 - (1 - f y)^n
  have sm (n) : ContDiff ℝ ∞ (p n) := contDiff_const.sub ((contDiff_const.sub cf).pow n)
  have bd (n) (y) : ‖p n y‖ ≤ 1 := by
    obtain ⟨l,t⟩ := rf (mem_range_self y)
    rw [Real.norm_eq_abs]
    have w : 0 ≤ 1-f y := sub_nonneg.mpr t
    rw [abs_le]
    unfold p
    constructor
    · linarith [pow_le_one₀ w (sub_le_self 1 l) (n := n)]
    exact sub_le_self _ (pow_nonneg w n)
  rw [← integral_indicator (o.measurableSet.preimage m)]
  have l : Tendsto (fun n => ∫ x, p n (u x) * r x ∂μ) atTop
      (𝓝 (∫ x, (u ⁻¹' s).indicator r x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖r x‖)
      (fun n => (((sm n).continuous.measurable.comp m).aestronglyMeasurable.mul
        a.aestronglyMeasurable)) a.norm ?_ ?_
    · intro n
      filter_upwards with x
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (bd n _)
    filter_upwards with x
    by_cases hx : u x ∈ s
    · have nz : f (u x) ≠ 0 := by rwa [← sf] at hx
      obtain ⟨l,t⟩ := rf (mem_range_self (u x))
      have z := _root_.tendsto_pow_atTop_nhds_zero_of_lt_one
        (sub_nonneg.mpr t) (sub_lt_self 1 (lt_of_le_of_ne l nz.symm))
      rw [indicator_of_mem (show x ∈ u ⁻¹' s from hx)]
      simpa only [sub_zero,one_mul] using! (tendsto_const_nhds (x := (1:ℝ)) |>.sub z).mul_const (r x)
    · have eq : f (u x) = 0 := not_ne_iff.mp fun q => hx (sf ▸ q)
      simp [p,eq,hx]
  simp_rw [fun n => h (p n) (sm n)] at l
  exact tendsto_nhds_unique l tendsto_const_nhds

theorem Annihilates.set (h : Annihilates μ u r) (m : Measurable u) (a : Integrable r μ)
    (hs : MeasurableSet s) : (∫ x in u ⁻¹' s, r x ∂μ) = 0 := by
  induction s, hs using MeasurableSet.induction_on_open with
  | isOpen s o => exact h.on_open m a o
  | compl s b ih =>
    have z := h.on_open m a isOpen_univ
    rw [preimage_univ,setIntegral_univ] at z
    rw [preimage_compl,setIntegral_compl (b.preimage m) a,z,ih,sub_zero]
  | iUnion f d b ih =>
    rw [preimage_iUnion]
    have t := hasSum_integral_iUnion (fun j => (b j).preimage m)
      (fun i j n => (d n).preimage u) a.integrableOn
    simp_rw [ih] at t
    exact t.unique hasSum_zero

end QINilpotent.PaperII.Admissible
