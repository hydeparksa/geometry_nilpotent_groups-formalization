module

public import QINilpotent.PaperI.AreaStationary.Incoming

/-! At the scale of a split both portions of the interval fit in a single fixed compact box. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {X : L}
    {a d u v w r s l m : ℝ} {S : Action G (Hilbert μ)} {σ : DyadicLaw G}
    {x y z : Hilbert μ} {f k : G → Hilbert μ}
    [IsProbabilityMeasure μ] {F : ℕ → G → Hilbert μ}

theorem dyadic_length (ha : 0 < a) {R : ℝ} (hR : 1 ≤ R) :
    ∃ n : ℕ, R ≤ (2^n:ℝ)^a ∧ (2^n:ℝ)^a ≤ R*2^a := by
  obtain ⟨n,hn,hs⟩ := exists_nat_pow_near hR
    (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) ha)
  have he (m : ℕ) : (2^m:ℝ)^a = ((2:ℝ)^a)^m := by
    rw [← Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num)]
  exact ⟨n+1,by rw [he]; exact hs.le,by
    rw [he,pow_succ]
    exact mul_le_mul_of_nonneg_right hn (by positivity)⟩

omit [IsProbabilityMeasure μ] in
theorem IncomingCost.split [IsTopologicalGroup G] (h : IncomingCost e σ S X a d f)
    (I : Letter e σ S X a) (hc : Continuous f) (ha : 0 < a) (hw : 0 ≤ w) (hd : d ≤ a*w) :
    SplitCost w (I.flow.defect (based e X f)) := by
  let path (t : ℝ) := e.exp (t • X)
  have hp : Continuous path := e.exp.continuous.comp (continuous_id.smul continuous_const)
  obtain ⟨K,hK,b⟩ := h.raise hd _ (isCompact_Icc.image hp : IsCompact (path '' Icc 0 1))
  refine ⟨_,hK.scale (by positivity : 0 ≤ ((2:ℝ)^a)^w), fun s t hs ht he => ?_⟩
  obtain ⟨n,hn,hN⟩ := dyadic_length ha he
  have hn' : 0 < (2^n:ℝ)^a := by positivity
  have h₁ : s/(2^n:ℝ)^a ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hs hn'.le,(div_le_one hn').mpr (by linarith)⟩
  have h₂ : t/(2^n:ℝ)^a ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg ht hn'.le,(div_le_one hn').mpr (by linarith)⟩
  have hv := b n (path (s/(2^n:ℝ)^a),t/(2^n:ℝ)^a) ⟨mem_image_of_mem path h₁,h₂⟩
  dsimp only [path] at hv
  rw [I.dilation,mul_div_cancel₀ _ hn'.ne',mul_div_cancel₀ _ hn'.ne'] at hv
  rw [I.based_defect hc]
  refine hv.mono fun p => ?_
  rw [Real.rpow_mul (by positivity)]
  have he' := Real.rpow_le_rpow hn'.le hN hw
  rw [Real.mul_rpow (add_nonneg hs ht) (by positivity)] at he'
  exact (mul_le_mul_of_nonneg_left he' (hK.nonneg p)).trans_eq (by ring)

end QINilpotent.PaperI.Areas
