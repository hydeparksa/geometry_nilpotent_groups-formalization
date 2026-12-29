module

public import QINilpotent.PaperI.LoopEquations.Pair

/-! A measured row bound on a list restricts to every arm, with exponent divided by the weight of the letter. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} [Fintype ι]
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X Y : L} {S : Action G (Hilbert μ)}
    {R : Potential S T} {A B : Coefficients Ω U}

variable {σ : DyadicLaw G} {a d w : ℝ} {p : ι → ℝ} {c : Coordinates T ι}
    (m : Measured σ R c p) (I : Letter e σ S X a)

include I in
theorem ray_of_box {f : G → Hilbert μ} (h : BoxCost d (sample σ f)) (ha : 0 < a)
    (hw : 0 ≤ w) (hd : d ≤ a*w) : RayPower e (fun g p => size p (f g)) X w := by
  let path (t : ℝ) := e.exp (t • X)
  have hc : Continuous path := e.exp.continuous.comp (continuous_id.smul continuous_const)
  obtain ⟨K,hK,b⟩ := (h _ (isCompact_Icc.image hc : IsCompact (path '' Icc (-1) 1))).raise hd
  refine ⟨_,hK.scale (by positivity : 0 ≤ ((2:ℝ)^a)^w), fun r hr t ht p hp he => ?_⟩
  obtain ⟨n,hn,hN⟩ := dyadic_length ha hr
  have hn' : 0 < (2^n:ℝ)^a := by positivity
  have hh : t/(2^n:ℝ)^a ∈ Icc (-1:ℝ) 1 := by
    rw [Set.mem_Icc,← abs_le,abs_div,abs_of_pos hn']
    exact (div_le_one hn').mpr (ht.trans hn)
  have hv := (b n _ (mem_image_of_mem path hh)).le p hp he
  change size p (f (σ.act _ (e.exp (_ • X)))) ≤ _ at hv
  rw [I.dilation,mul_div_cancel₀ _ hn'.ne'] at hv
  refine hv.trans ?_
  have hi := Real.rpow_le_rpow hn'.le hN hw
  rw [← Real.rpow_mul (by positivity),Real.mul_rpow (by linarith : 0 ≤ r) (by positivity)] at hi
  exact (mul_le_mul_of_nonneg_left hi (hK.nonneg p)).trans_eq (by ring)

include m in
theorem Measured.row (l : Dual ℝ U) (hz : ∀ x ∈ T.common, l x = 0)
    (hd : ∀ i, l (c.e i) ≠ 0 → p i ≤ d) :
    BoxCost d (sample σ (R.row l)) := by
  intro B hB
  exact ((m.boxes hB).function l hz hd).cost (fun _ _ _ => R.row_ae l _)

end QINilpotent.PaperI.Loops
