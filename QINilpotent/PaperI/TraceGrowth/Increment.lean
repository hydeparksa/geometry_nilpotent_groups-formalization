module

public import QINilpotent.PaperI.TraceTime.Theorem

/-! A uniform estimate for the derivatives on compact boxes gives an estimate for increments along every short segment. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {B : Submodule ℝ U} {x y : U}
    {X Y : Submodule ℝ (Dual ℝ U)} {C : Submodule ℝ (U →ₗ[ℝ] Dual ℝ U)}
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Z Z' : L} {S : Action G (Hilbert μ)}
    {R : Powers.Potential S T} {A A' : Coefficients Ω U}
    {σ : DyadicLaw G} {a b d u v s t : ℝ} {l k : Dual ℝ U}
variable [IsProbabilityMeasure μ] [IsTopologicalGroup G] {K : Set G}
    {f h : G → Hilbert μ}

variable (I : Letter e σ S Z a) (hc : Continuous h)
    (rate : ∀ g, HasDerivAt (fun t : ℝ => f (g * e.exp (t • Z))) (h g) 0)

include I rate

omit [IsProbabilityMeasure μ] [IsTopologicalGroup G] in
theorem scaled_rate (n : ℕ) (g : G) (t : ℝ) :
    HasDerivAt (Areas.along e Z (sample σ f n) g)
      (((2^n:ℝ)^a) • Areas.along e Z (sample σ h n) g t) t := by
  have he (f : G → Hilbert μ) (s : ℝ) :
      Areas.along e Z (sample σ f n) g s =
        Areas.along e Z f (σ.act n g) ((2^n:ℝ)^a*s) := by
    rw [Areas.along,sample,map_mul,I.dilation,Areas.along]
  have hs := (line_derivative rate (σ.act n g) ((2^n:ℝ)^a*t)).scomp t
    ((hasDerivAt_id' t).const_mul ((2^n:ℝ)^a))
  simpa only [Function.comp_def,mul_one,← he] using! hs

include hc

theorem increment (hh : BoxCost d (sample σ h)) (ha : a+d ≤ u) (hK : IsCompact K) :
    CostOn (K ×ˢ Icc (-1:ℝ) 1) u
      (fun n p => sample σ f n (p.1 * e.exp (p.2 • Z)) - sample σ f n p.1) := by
  let L₀ := fun t : ℝ => e.exp (t • Z)
  have he : Continuous L₀ := e.exp.continuous.comp (continuous_id.smul continuous_const)
  obtain ⟨J,hJ,hb⟩ := hh _ (hK.mul (isCompact_Icc.image he : IsCompact (L₀ '' Icc (-1) 1)))
  refine CostOn.raise (d := u) (u := a+d) ?_ ha
  refine ⟨J,hJ,fun n p hp => ?_⟩
  let w := fun s => ((2^n:ℝ)^a) • Areas.along e Z (sample σ h n) p.1 s
  have hw : Continuous w := (line_cont e Z (sample_cont σ hc n) p.1).const_smul ((2^n:ℝ)^a)
  have hi := hw.intervalIntegrable (μ := volume) 0 p.2
  have hd : ∫ s in (0:ℝ)..p.2, w s =
      sample σ f n (p.1 * e.exp (p.2 • Z)) - sample σ f n p.1 := by
    simpa only [Areas.along,zero_smul,e.zero,mul_one] using!
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => scaled_rate I rate n p.1 s) hi
  dsimp only
  rw [← hd]
  have ht := hp.2
  have hs : uIcc 0 p.2 ⊆ Icc (-1) 1 :=
    Icc_subset_Icc (le_min (by norm_num) ht.1) (max_le zero_le_one ht.2)
  have hm (s) (hz : s ∈ uIcc 0 p.2) : Bound (fun q => (2^n:ℝ)^a*(J q*(2^n:ℝ)^d)) (w s) :=
    (hb n _ ⟨p.1,hp.1,L₀ s,mem_image_of_mem L₀ (hs hz),rfl⟩).scale (by positivity)
  refine (Bound.interval hi hm).mono fun q => ?_
  rw [sub_zero,Real.rpow_add (by positivity),mul_left_comm ((2^n:ℝ)^a) (J q)]
  exact mul_le_of_le_one_left (mul_nonneg (hJ.nonneg _) (by positivity)) (abs_le.mpr ht)

end QINilpotent.PaperI.Traces
