module

public import QINilpotent.PaperI.AreaWeak.Family

/-! A bound on compact boxes gives weak control on arbitrary compact tests. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {d u : ℝ} {w v : Family e μ}

def BoxCost (u : ℝ) (f : ℕ → G → Hilbert μ) := ∀ B : Set G, IsCompact B → CostOn B u f

def LineCost (e : ExpChart G L) (X : L) (u : ℝ) (f : ℕ → G → Hilbert μ) :=
  ∀ B : Set G, IsCompact B → CostOn (B ×ˢ Icc (0:ℝ) 1) u
    (fun n p => total (along e X (f n) p.1) p.2)

theorem supported_zero {K : Set L} {φ : Kernel e} (h : Supported K φ)
    {g : G} (hg : g ∉ e.exp '' K) : φ.val g = 0 := by
  have hn : e.exp.symm g ∉ tsupport (value φ) :=
    fun m => hg ⟨_,h m,e.exp.apply_symm_apply g⟩
  simpa only [value,e.exp.apply_symm_apply] using image_eq_zero_of_notMem_tsupport hn

variable [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsFiniteMeasureOnCompacts ν]

theorem pair_major {K : Set L} {φ : Kernel e} {f : G → Hilbert μ}
    (hf : Continuous f) (hK : IsCompact K) (h : Supported K φ) (ha : SmallTest 0 1 φ) :
    |pair ν f hf φ| ≤ ∫ g in e.exp '' K, |f g| ∂ν := by
  have hk := hK.image e.exp.continuous
  rw [pair_apply,← setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.exp '' K)
    (fun g hg => by rw [supported_zero h hg,zero_smul])]
  refine abs_integral (pair_int ν f hf φ).integrableOn
    ((abs_cont hf).continuousOn.integrableOn_compact hk) (fun g => ?_)
  rw [abs_smul_eq]
  exact (smul_le_smul_of_nonneg_right (test_bound ha _) (abs_nonneg _)).trans_eq (one_smul _ _)

theorem BoxCost.weak [IsProbabilityMeasure μ] {f : ℕ → G → Hilbert μ} (h : BoxCost d f)
    (hf : ∀ n, Continuous (f n)) : WeakCost d (paired (e := e) ν f hf) := by
  intro K hK
  have hk := hK.image e.exp.continuous
  obtain ⟨J,hJ,hb⟩ := h _ hk
  refine ⟨0,_,fun n => ∫ g in e.exp '' K, |f n g| ∂ν,
    hJ.scale (measureReal_nonneg (μ := ν) (s := e.exp '' K)),fun n => ?_,
    fun _ hs ha n => pair_major ν (hf n) hK hs ha⟩
  exact (Bound.setIntegral hk.measurableSet hk.measure_lt_top.ne
    ((abs_cont (hf n)).continuousOn.integrableOn_compact hk)
    (fun p => mul_nonneg (hJ.nonneg p) (by positivity)) (fun g hg => (hb n g hg).abs)).mono
    fun _ => le_of_eq (mul_assoc _ _ _).symm

end QINilpotent.PaperI.Areas
