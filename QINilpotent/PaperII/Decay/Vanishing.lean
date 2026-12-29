module

public import QINilpotent.PaperII.Decay.Moments

/-! A test with vanishing moments sees only the quadratic error in the
contact equations. The annihilator argument keeps the estimate uniform
over all maps with the same centring constants. -/
@[expose] public section
namespace QINilpotent.PaperII.Decay
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Cartan Variation
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {S A U : ℝ}

open Energy


theorem vector_control {ι : Type*} {w : ι → ℝ} {u : ι → V}
    (h : ∀ F ∈ (Variation.controlled w).dualAnnihilator, vectorFunctional F u = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖u j‖ ≤ C*w j := by
  let b := Module.finBasis ℝ V
  have p (d : Fin (finrank ℝ V)) := control_of_annihilators (w := w)
    (u := fun j => b.coord d (u j)) (fun F hf => by
      rw [← vectorFunctional_eval F u (b.coord d),h F hf,map_zero])
  choose C hc bd using p
  refine ⟨∑ d, C d * ‖b d‖,Finset.sum_nonneg fun d _ => mul_nonneg (hc d) (norm_nonneg _),fun j => ?_⟩
  rw [← b.sum_repr (u j),Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [norm_smul,mul_right_comm (C d)]
  exact mul_le_mul_of_nonneg_right (bd d j) (norm_nonneg _)

abbrev CentredMap (S A U : ℝ) :=
  {F : G → G // LocallyLipschitz F ∧ Centred μ e F 2 S (A * energy H μ F U)}

noncomputable def observable (F : G → G) (hf : LocallyLipschitz F) :=
  H.first.comp (distribution μ e (ball (1 : G) 2) (H.displacement_local hf).continuous)

omit [SecondCountableTopology G] in
theorem observable_eq (hf : LocallyLipschitz F) (ζ : Test e (ball (1 : G) 2)) :
    observable H μ F hf ζ = ∫ x, ζ.val x • H.offset F x ∂μ := by
  change H.first.toContinuousLinearMap (∫ x, ζ.val x • Stratified.displacement e F x ∂μ) = _
  rw [← ContinuousLinearMap.integral_comp_comm _
    (test_smul_int μ ζ (H.displacement_local hf).continuous)]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_smul]
  congr 1
  exact H.injective ((H.incl_first _).trans (H.offset_layer F x).symm)

theorem vanishing (hs : H.tensor.first = ⊥) (S : ℝ) (ha : 0 ≤ A) (hu : 2 ≤ U) :
    ∃ n : ℕ, ∀ ζ : Test e (ball (1 : G) 2), moments μ e _ n ζ = 0 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ j : CentredMap H μ S A U,
        ‖observable H μ j.val j.property.1 ζ‖ ≤ C * energy H μ j.val U := by
  let I := CentredMap H μ S A U
  let u := fun j : I => distribution μ e (ball (1 : G) 2)
    (H.displacement_local j.property.1).continuous
  let w := fun j : I => energy H μ j.val U
  have contact : ApproxContact H w u := by
    intro η v
    obtain ⟨C,hc,h⟩ := tested_bound H μ S η v
    let z := fun j : I => ∫ x, η.val x • Energy.gradient H j.val x v ∂μ
    refine ⟨fun j => i (z j),C * Real.sqrt A,by positivity,
      fun j => mem_first_stratum e i (z j),fun j => ?_⟩
    refine (congrArg (‖·‖) (tested_error H μ j.property.1 η v)).le.trans
      ((h 2 U le_rfl hu _ j.property.1 j.property.2.1).trans ?_)
    have b := Real.sqrt_le_sqrt j.property.2.2
    rw [Real.sqrt_mul ha] at b
    change Real.sqrt _ ≤ _ * Real.sqrt (w j) at b
    change C * (_ * Real.sqrt (w j)) ≤ _
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b (Real.sqrt_nonneg _)) hc).trans ?_
    rw [mul_assoc (Real.sqrt A),Real.mul_self_sqrt (energy_nonneg H μ j.val U),mul_assoc]
  obtain ⟨n,d⟩ := moment_order H μ hs (by norm_num : (0 : ℝ) < 2)
  refine ⟨n,fun ζ hz => vector_control (w := w) (u := fun j : I => observable H μ j.val
    j.property.1 ζ) (fun F hf => ?_)⟩
  have eq := d (combined F u) (contact.contact H hf) ζ hz
  rw [combined_apply,vectorFunctional_map] at eq
  exact eq

end QINilpotent.PaperII.Decay
