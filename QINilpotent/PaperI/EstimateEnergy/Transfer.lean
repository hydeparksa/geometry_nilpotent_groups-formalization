module

public import QINilpotent.PaperI.EstimateEnergy.Drift

/-! The shear commutes with the dilations and intertwines the rows.
In particular the fixed order is unchanged, although its random
constant may increase. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Drift
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap
open Operator Scaling Geometry.Free

variable {V ι κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype κ] {c : ℕ} (R : Geometry.Free.Drift V ι κ)
    (F : Geometry.Free.Model V c) (A : GradedScale F.e)
    [MeasurableSpace F.L] [BorelSpace F.L] (ν : Measure F.L) [IsAddHaarMeasure ν]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {z : Ω → κ → ℝ} {W : Raw F.L Ω} {q α : ℝ} (hq : 1 < q)

omit [MeasurableSpace F.L] [BorelSpace F.L] in
theorem shear_order (z : Ω → κ → ℝ) (hw : FixedOrder μ W) :
    FixedOrder μ (shear R F z W) := by
  obtain ⟨m,hm⟩ := hw
  refine ⟨m,?_⟩
  filter_upwards [hm] with ω ho
  intro n
  obtain ⟨C,hC,k⟩ := ho n
  let L := R.linear F (z ω)
  let U := R.linear F (-z ω)
  let D := max 1 (max ‖L‖ ‖U‖)
  have hd : 1 ≤ D := le_max_left _ _
  have hl : ‖L‖ ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hu : ‖U‖ ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C * D^(m+m),by positivity,fun f B hB hf => ?_⟩
  rw [mul_assoc]
  apply k _ _ (by positivity)
  intro j hj x
  have hx : 1+‖x‖ ≤ D * (1+‖L x‖) := by
    have e : U (L x) = x := (R.equiv F (z ω)).symm_apply_apply _
    have b := U.le_opNorm (L x)
    rw [e] at b
    rw [mul_add,mul_one]
    exact add_le_add hd (b.trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _)))
  have ht := (jet_linear f.smooth' L x j).trans (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) hl j).trans (pow_le_pow_right₀ hd hj)) (norm_nonneg _))
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) hx _) ht (norm_nonneg _)
    (by positivity)).trans
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hf j hj (L x))
    (pow_nonneg (zero_le_one.trans hd) (m+m)))
  rw [mul_pow,pow_add]
  ring_nf
  rfl

variable (T : Letters ι)
    (eig : ∀ j r, A.act r (F.i (R.b j)) = r^T.weight j • F.i (R.b j))
    (wt : ∀ k, T.weight R.y = T.weight (R.i k) + T.weight (R.j k))
include eig wt

omit [MeasurableSpace F.L] [BorelSpace F.L] [MeasurableSpace Ω] in
theorem shear_scale (z : Ω → κ → ℝ) (scale : ExactScale A hq α W) :
    ExactScale A hq α (shear R F z W) := by
  intro n j ω f
  simp only [shear,ContinuousLinearMap.comp_apply,pull_push R F (z ω) A T eig wt]
  exact scale n j ω _

variable [IsProbabilityMeasure μ]

theorem shear_row (ha : 0 < α) (hz : PolyMoments μ z) (scale : ExactScale A hq α W)
    {P : Operator ι} {d : ℕ} (hw : Weighted T.weight d P)
    (h : RawHigh F.e μ (Square μ) ν (applied F.H.central (fun ω => twisted R F (z ω)) P W)) :
    RawHigh F.e μ (Square μ) ν
      (applied F.H.central (fun _ => F.i ∘ R.b) P (shear R F z W)) := by
  let Y := fun ω => twisted R F (z ω)
  have hom : ∀ ω, HomogeneousS A d (onS F.H.central (Y ω) P) := fun ω => hw.homogeneous F.H.central (Y ω) A
    (twisted_weight R F (z ω) A T eig wt)
  have hp := zero_lt_one.trans hq
  have tr := shear_high R F A ν hq (div_pos ha (pow_pos hp d)) hz (scale.operator hom) h
  have eq : applied F.H.central (fun _ => F.i ∘ R.b) P (shear R F z W) =
      shear R F z (applied F.H.central Y P W) := by
    funext n ω
    apply ContinuousLinearMap.ext
    intro f
    simp only [shear,applied,ContinuousLinearMap.comp_apply,Y,pull_op]
  rw [eq]
  exact tr

end QINilpotent.PaperI.Estimates.Heat.Drift
