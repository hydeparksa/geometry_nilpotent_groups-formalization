module

public import QINilpotent.PaperI.AreaAffine.Rescale

/-! The smoothed averages of a normalised increment form a square sequence. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure
open PaperII
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {ι : Type*} [Fintype ι] (H : Stratified e δ i c) (v : Basis ι ℝ V)
    {w : Family e μ} {φ : Kernel e}
variable {σ : DyadicLaw G} {S : Action G (Hilbert μ)} {f : G → Hilbert μ}
    {s u : ℝ} {a b : ℕ → Hilbert μ} {B : Set G}
variable [MeasurableSpace L] [BorelSpace L] {ρ : Measure L} [IsAddHaarMeasure ρ]
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsHaarMeasure ν]
    [IsAddHaarMeasure (ν.map e.exp.symm)]

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] [MeasurableSpace L] [BorelSpace L]
    [MeasurableSpace G] [BorelSpace G] in
theorem WeakCost.initial (h : WeakCost u w) (φ : Kernel e) : PolyMoments μ (w 0 φ) := by
  obtain ⟨b,K,M,hK,hM,hb⟩ := h _ (value_compact φ).isCompact
  obtain ⟨C,hC,hφ⟩ := exists_smallTest φ b
  have hm : Bound K (M 0) := by simpa only [pow_zero,Real.one_rpow,mul_one] using hM 0
  have hp : 0 < C := by linarith
  have he := hb (C⁻¹ • φ) (Supported.smul (φ := φ) (K := tsupport (value φ)) Subset.rfl _)
    (hφ.scale hp) 0
  rw [map_smul,abs_smul_eq,abs_of_pos (inv_pos.mpr hp)] at he
  have hd := smul_le_smul_of_nonneg_left he hp.le
  rw [smul_inv_smul₀ hp.ne'] at hd
  exact ((hm.scale hp.le).poly (hK.scale hp.le)).of_le
    (Lp.memLp _).aestronglyMeasurable ((abs_le_ae hd).mono fun _ hv => hv.trans (le_abs_self _))

theorem FirstControl.average (hs : 0 < s) (hf : Continuous f)
    (h : FirstControl H v (ν.map e.exp.symm)
      (paired ν (normalised σ s f) (normalised_cont σ s hf)))
    (hφ : Centred (ν.map e.exp.symm) φ) (h₀ : PolyMoments μ (pair ν f hf φ)) :
    Squares (fun n => paired ν (normalised σ s f) (normalised_cont σ s hf) n φ) := by
  let w : Family e μ := paired ν (normalised σ s f) (normalised_cont σ s hf)
  apply Squares.difference (q := ((2:ℝ)^s)⁻¹) (by positivity)
    (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hs))
  · simpa only [paired,pair_apply,normalised,sample,pow_zero,Real.one_rpow,inv_one,one_smul,
      Nat.cast_zero,σ.zero] using h₀
  have hh : Squares (fun n => w (n+1) (φ - dilate σ (-1) φ)) :=
    (h.fixed H v (hφ.balanced H σ (-1))).raw.forward 1
  simp only [w,map_sub,normalised_dilate (ν := ν) σ s hf φ] at hh
  exact hh

theorem FirstControl.average_of_box [IsProbabilityMeasure μ] (hs : 0 < s) (hf : Continuous f)
    (h : FirstControl H v (ν.map e.exp.symm)
      (paired ν (normalised σ s f) (normalised_cont σ s hf)))
    (hφ : Centred (ν.map e.exp.symm) φ) (hB : BoxCost u (sample σ f)) :
    Squares (fun n => paired ν (normalised σ s f) (normalised_cont σ s hf) n φ) := by
  apply h.average H v hs hf hφ
  simpa only [paired,pair_apply,sample,Nat.cast_zero,σ.zero] using
    (hB.weak ν (sample_cont σ hf)).initial φ

end QINilpotent.PaperI.Areas
