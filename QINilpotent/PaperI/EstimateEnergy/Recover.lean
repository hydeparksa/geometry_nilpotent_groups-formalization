module

public import QINilpotent.PaperI.EstimateEnergy.Window
public import QINilpotent.PaperI.EstimateEnergy.Frame
public import QINilpotent.PaperI.EstimateEnergy.Moment
public import QINilpotent.PaperI.EstimateEnergy.Outer
public import QINilpotent.PaperI.EstimateEnergy.Rescale

/-! Recovering the distribution after the local square estimate. Point
 evaluation costs a fixed number of derivatives, paid only once. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap
open OrthogonalAction

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)

variable [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]
    (δ : Dilations G)

omit [MeasurableSpace L] [BorelSpace L] in
private theorem reflect_word {ι : Type*} (X : Basis ι ℝ L)
    (w : List ι) (φ : Kernel e) (W : 𝓢(L,ℝ) →L[ℝ] ℝ) :
    frameWord e X w (fun x => leftSmooth C (asSchwartz φ) W (-x)) =
      fun x => leftSmooth C (asSchwartz (rightK C.smooth X w.reverse φ)) W (-x) := by
  induction w generalizing φ with
  | nil => rfl
  | cons j w ih =>
    change frameWord e X w (leftDeriv e (X j) _) = _
    rw [reflected_derivative,List.reverse_cons,rightK_snoc C.smooth X w.reverse j,mul_apply_eq_comp]
    exact ih _

theorem localNorm_neg (f : L → ℝ) : localNorm ν (fun x => f (-x)) = localNorm ν f := by
  unfold localNorm
  rw [← integral_indicator measurableSet_closedBall,← integral_indicator measurableSet_closedBall,
    ← integral_neg_eq_self _ ν]
  simp [Set.indicator,mem_closedBall]

include δ in
theorem recover_unit (b m : ℕ) :
    ∃ E : ℝ, 0 < E ∧ ∀ (W : 𝓢(L,ℝ) →L[ℝ] ℝ) {A : ℝ},
      (∀ K : Kernel e, UnitTest ν b m K →
        localNorm ν (leftSmooth C (asSchwartz K) W) ≤ A) →
      ∀ φ : Kernel e, UnitTest ν (b + (finrank ℝ L + 1)) m φ → |W (asSchwartz φ)| ≤ E * A := by
  let X := Module.finBasis ℝ L
  let n := finrank ℝ L + 1
  let S := frameWords (Fin (finrank ℝ L)) n
  obtain ⟨H,hH,ev⟩ := frame_evaluation X C.smooth ν
  choose D hD hd using fun w : List (Fin (finrank ℝ L)) =>
    rightK_size C.smooth X w.reverse (isCompact_closedBall (0:L) 1) b
  let d := ∑ w ∈ S, D w
  have le (w) (hw : w ∈ S) : D w ≤ d :=
    Finset.single_le_sum (f := D) (fun u _ => (hD u).le) hw
  have pd := (hD []).trans_le (le [] (mem_frameWords.mpr (by simp)))
  refine ⟨H*d,mul_pos hH pd,fun W {A} bound φ hφ => ?_⟩
  have he : window C (asSchwartz (OrthogonalAction.reflect φ)) (-0) = asSchwartz φ := by
    ext z
    simp [window_apply,asSchwartz_apply,reflect_value,ExpChart.product,e.zero]
  rw [← he,mul_assoc]
  apply ev ((leftSmooth_contDiff C (OrthogonalAction.reflect φ) W).comp contDiff_neg)
  intro w hw
  change localNorm ν (frameWord e X w (fun x => leftSmooth C _ W (-x))) ≤ _
  rw [reflect_word,localNorm_neg]
  have hs : Supported (closedBall 0 1) (OrthogonalAction.reflect φ) := by
    apply hφ.support.reflect.mono
    rintro x ⟨y,hy,rfl⟩
    simpa [mem_closedBall] using hy
  have hc := hφ.centred.reflect.word δ C.smooth X w.reverse
  have hb := hd w hs (hφ.size.reflect.mono (by simpa using hw) le_rfl)
  rw [mul_one] at hb
  have h := bound _ ⟨(hs.rightK C.smooth X w.reverse).smul d⁻¹,
    (hb.mono le_rfl (le w (mem_frameWords.mpr hw))).scale pd,hc.smul ν d⁻¹⟩
  rw [asSchwartz_smul,localNorm_smul,abs_of_pos (inv_pos.mpr pd)] at h
  exact (inv_mul_le_iff₀ pd).mp h

open Scaling
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : GradedScale e} {q α : ℝ} {hq : 1 < q} {W : Raw L Ω}

include δ in
/-- The order of ordinary cancellation is independent of the compact set.
Only the shift in scale and the resulting square majorant depend on it. -/
theorem recover_high (ha : 0 < α) (scale : ExactScale A hq α W)
    {b m : ℕ} {F : ℕ → Ω → ℝ} (hF : Square μ F)
    (bound : ∀ᵐ ω ∂μ, ∀ n, ∀ K : Kernel e, UnitTest ν b m K →
      localNorm ν (leftSmooth C (asSchwartz K) (W n ω)) ≤ F n ω) :
    RawHigh e μ (Square μ) ν W := by
  obtain ⟨E,hE,ev⟩ := recover_unit C ν δ b m
  obtain ⟨l,hl⟩ := of_moments C ν m
  refine ⟨l,fun K hK => ?_⟩
  let k := b + (finrank ℝ L + 1)
  obtain ⟨d,hd⟩ := compress A ν hK k
  obtain ⟨j,hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually hd).exists
  have hp := pow_pos (zero_lt_one.trans hq) j
  have hd' := pow_pos hp d
  refine ⟨k,_,(hF.forward j).scale (α^j * ((q^j)^d * E)),?_⟩
  filter_upwards [bound] with ω hω n φ hs hc hb
  obtain ⟨ψ,eq,supp,cent,sz⟩ := hj hp hs (hl φ hc) hb
  have u := ev (W (n+j) ω) (hω (n+j)) _
    ⟨supp.smul ((q^j)^d)⁻¹,sz.scale hd',cent.smul ν _⟩
  rw [asSchwartz_smul,map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hd')] at u
  have law := scale n j ω (asSchwartz ψ)
  rw [eq,A.push_inverse,← eq] at law
  rw [law,abs_mul,abs_of_pos (pow_pos ha _),mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ hd').mp u) (pow_pos ha _).le

end QINilpotent.PaperI.Estimates.Heat.Energy
