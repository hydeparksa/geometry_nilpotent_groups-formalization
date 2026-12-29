module

public import QINilpotent.PaperI.AreaWeak.Lines
public import QINilpotent.PaperI.EstimateFlux.Straight

/-! Averaging over left-invariant lines uses only right invariance of Haar measure. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure

variable {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {X : L}
    {f : G → Hilbert μ} {φ : Kernel e} {C : ℝ} {K : Set L}

def strip (e : ExpChart G L) (X : L) (K : Set L) :=
  (fun p : L × ℝ => e.exp p.1 * (e.exp (p.2 • X))⁻¹) '' (K ×ˢ Icc (0:ℝ) 1)

theorem strip_compact (e : ExpChart G L) (X : L) (hK : IsCompact K) :
    IsCompact (strip e X K) :=
  (hK.prod isCompact_Icc).image ((e.exp.continuous.comp continuous_fst).mul
    (e.exp.continuous.comp (continuous_snd.smul continuous_const)).inv)

omit [IsTopologicalGroup G] in
theorem strip_zero (h : Supported K φ) (f : G → Hilbert μ)
    (g : G) (hg : g ∉ strip e X K) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    along e X (fun x => φ.val x • f x) g t = 0 := by
  let y := g * e.exp (t • X)
  have hn : e.exp.symm y ∉ tsupport (value φ) := by
    intro hy
    exact hg ⟨(e.exp.symm y,t),⟨h hy,ht⟩,by simp [y]⟩
  have hh : φ.val y = 0 := by
    simpa only [value,e.exp.apply_symm_apply] using image_eq_zero_of_notMem_tsupport hn
  exact (congrArg (fun c : ℝ => c • f y) hh).trans (zero_smul _ _)

variable [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
    [IsFiniteMeasureOnCompacts ν] [SFinite ν] [ν.IsMulRightInvariant]

omit [SFinite ν] in
theorem translated_pair (X : L) (hf : Continuous f) (h : Supported K φ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ g in strip e X K, along e X (fun x => φ.val x • f x) g t ∂ν) =
      pair ν f hf φ := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun g hg => strip_zero h f g hg t ht)]
  exact integral_mul_right_eq_self (fun x => φ.val x • f x) _

theorem sweep_pair (X : L) (hf : Continuous f) (hK : IsCompact K) (h : Supported K φ) :
    (∫ g in strip e X K, sweep e X (fun x => φ.val x • f x) g ∂ν) =
      pair ν f hf φ := by
  let A (g : G) := φ.val g • f g
  have hc : Continuous A := (test_cont φ).smul hf
  have hs := strip_compact e X hK
  have hi : Integrable (Function.uncurry (along e X A))
      ((ν.restrict (strip e X K)).prod (volume.restrict (Icc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (along_cont e X hc).continuousOn.integrableOn_compact (hs.prod isCompact_Icc)
  change (∫ g in strip e X K, sweep e X A g ∂ν) = _
  simp only [sweep,total,intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc]
  rw [integral_integral_swap hi]
  refine (setIntegral_congr_fun measurableSet_Icc
    (g := fun _ => pair ν f hf φ) (fun _ ht => translated_pair ν X hf h ht)).trans ?_
  simp [Measure.real]

end QINilpotent.PaperI.Areas
