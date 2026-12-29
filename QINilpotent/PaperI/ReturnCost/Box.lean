module

public import QINilpotent.PaperI.ReturnCost.Tail

/-! Integration on a compact box preserves the old cost and the polynomial control of moments. -/
@[expose] public section
namespace QINilpotent.PaperI.Returns
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure Estimates Transfer
open PaperII (Dilations Stratified OrthogonalAction)
open PaperII.OrthogonalAction (diff)
open Areas (Bound BoxCost sample sample_cont paired shifted shifted_cont atHeight atHeight_apply)
open scoped CompactlySupported

variable {G L V ι : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {σ : DyadicLaw G} {w : ι → L} {a : ι → ℝ}
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} {H : Stratified e δ i c}
    {φ ψ : Kernel e} {m : ℕ}
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {x y : Hilbert μ} {f : G → Hilbert μ}
    {s : ℝ} {α : ι → Hilbert μ}
variable [FiniteDimensional ℝ L] [IsProbabilityMeasure μ]
    {K : ℝ≥0∞ → ℝ} {a₀ b k : ℝ} {d : Mode}

omit [IsTopologicalGroup G] in
theorem integration_bound {R M : ℝ} (h : Regular e R M (weight φ))
    (hf : Continuous f) (hK : ∀ p, 0 ≤ K p)
    (b : ∀ y ∈ disc e R, Bound K (f y)) :
    Bound (fun p => (ν.real (disc e R) * M) * K p)
      (∫ y, φ.val y • f y ∂ν) := by
  have E := compact_disc e R
  have hM := h.nonneg
  have out (y : G) (hy : y ∉ disc e R) : φ.val y • f y = 0 := by
    rw [← weight_val,h.outside y hy,zero_smul]
  have u (y : G) (hy : y ∈ disc e R) : Bound (fun p => M * K p) (φ.val y • f y) :=
    ((b y hy).smul (φ.val y)).mono fun p => mul_le_mul_of_nonneg_right (h.finite _) (hK p)
  refine ⟨integral_all E.measurableSet E.measure_lt_top.ne (pair_int ν _ hf φ) out
    (fun y hy => (u y hy).all) (fun p hp ht => ⟨M*K p,mul_nonneg hM (hK p),
      fun y hy => (u y hy).le _ hp ht⟩),fun p hp ht => ?_⟩
  rw [mul_assoc]
  exact (integral_moment E.measurableSet E.measure_lt_top.ne (pair_int ν _ hf φ) out
    (le_trans (by norm_num) hp) (mul_nonneg hM (hK p))
    (fun y hy => (u y hy).all _ ht) (fun y hy => (u y hy).le _ hp ht)).2

omit [IsTopologicalGroup G] in
theorem box_integrated {X : Type*} {B : Set X} {F : ℕ → X → G → Hilbert μ}
    (ν : Measure G) [IsHaarMeasure ν] (φ : Kernel e)
    (hc : ∀ n x, Continuous (F n x))
    (h : ∀ J : Set G, IsCompact J → Areas.CostOn (B ×ˢ J) s
      (fun n z => F n z.1 z.2)) :
    Areas.CostOn B s (fun n x => ∫ y, φ.val y • F n x y ∂ν) := by
  obtain ⟨R,M,hM⟩ := weight_regular φ
  obtain ⟨K,hK,b⟩ := h _ (compact_disc e R)
  have c := mul_nonneg (show 0 ≤ ν.real (disc e R) from measureReal_nonneg) hM.nonneg
  refine ⟨_,hK.scale c,fun n x hx => ?_⟩
  have hb (p : ℝ≥0∞) := mul_nonneg (hK.nonneg p) (show 0 ≤ (2^n : ℝ)^s by positivity)
  exact (integration_bound (ν := ν) hM (hc n x) hb
    (fun y hy => b n (x,y) ⟨hx,hy⟩)).mono fun _ => (mul_assoc _ _ _).symm.le

omit [IsTopologicalGroup G] in
theorem sampled_cost (ν : Measure G) [IsHaarMeasure ν] (hf : Continuous f)
    (old : BoxCost k (sample σ f)) (φ : Kernel e) :
    Paid .single k (fun n => sampled e ν σ f hf n φ) := by
  obtain ⟨R,M,hM⟩ := weight_regular φ
  obtain ⟨K,hK,b⟩ := old _ (compact_disc e R)
  have c := mul_nonneg (show 0 ≤ ν.real (disc e R) from measureReal_nonneg) hM.nonneg
  refine Paid.of_bounds (hK.scale c) fun n => ?_
  have hb (p : ℝ≥0∞) := mul_nonneg (hK.nonneg p) (show 0 ≤ (2^n : ℝ)^k by positivity)
  exact (integration_bound (ν := ν) hM (sample_cont σ hf n) hb (b n)).mono
    fun _ => (mul_assoc _ _ _).symm.le

end QINilpotent.PaperI.Returns
