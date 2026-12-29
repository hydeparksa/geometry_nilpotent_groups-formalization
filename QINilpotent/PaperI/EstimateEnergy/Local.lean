module

public import QINilpotent.PaperII.Forms.Stokes

/-!
# A local energy identity for the heat row

Apply the heat operator to the square of a smooth real function. Moving
the entire operator onto a compactly supported test gives the spatial
energy without a mixed term. The function itself may have noncompact support.
-/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak
open scoped ContDiff

variable {G L V ι : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {f ψ : G → ℝ} (Y : L) (I : Finset ι) (X : ι → L)

/-- The time derivative plus the sum of spatial squares. Use `Y = 0`
when the system has no time letter. -/
noncomputable def heatRow (e : ExpChart G L) (Y : L) (I : Finset ι) (X : ι → L)
    (f : G → ℝ) (z : G) : ℝ :=
  field e Y f z + ∑ j ∈ I, field e (X j) (field e (X j) f) z

/-- Squared norm of the spatial gradient. -/
noncomputable def spatialSq (e : ExpChart G L) (I : Finset ι) (X : ι → L)
    (f : G → ℝ) (z : G) : ℝ :=
  ∑ j ∈ I, (field e (X j) f z)^2

variable (law : smoothLaw e)

include law in
theorem heat_cont (hf : smooth e f) : Continuous (heatRow e Y I X f) :=
  (hf.field law Y).continuous.add (continuous_finsetSum _ fun j _ =>
    ((hf.field law (X j)).field law (X j)).continuous)

include law in
theorem spatial_cont (hf : smooth e f) : Continuous (spatialSq e I X f) :=
  continuous_finsetSum _ fun j _ => (hf.field law (X j)).continuous.pow 2

include law in
theorem field_product {g : G → ℝ} (hf : smooth e f) (hg : smooth e g) (z : G) :
    field e Y (fun x => f x * g x) z = field e Y f z * g z + f z * field e Y g z := by
  have prod : smooth e (fun x => f x * g x) := ContDiff.mul hf hg
  have d := (field_zero law hf z Y).mul (field_zero law hg z Y)
  rw [zero_smul,e.zero,mul_one] at d
  exact (field_zero law prod z Y).unique d

include law in
private theorem second_square (hf : smooth e f) (z : G) :
    field e Y (field e Y (fun x => f x * f x)) z =
      2 * (field e Y f z)^2 + 2 * f z * field e Y (field e Y f) z := by
  have sq : smooth e (fun x => f x * f x) := ContDiff.mul hf hf
  have d := field_zero law hf z Y
  have k := field_zero law (hf.field law Y) z Y
  have p := (k.mul d).add (d.mul k)
  simp only [zero_smul,e.zero,mul_one] at p
  have a := field_zero law (sq.field law Y) z Y
  simp_rw [field_product Y law hf hf] at a
  exact (a.unique p).trans (by ring)

include law in
theorem heat_square (hf : smooth e f) (z : G) :
    heatRow e Y I X (fun x => f x * f x) z =
      2 * spatialSq e I X f z + 2 * f z * heatRow e Y I X f z := by
  unfold heatRow spatialSq
  simp_rw [field_product Y law hf hf,second_square _ law hf]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  ring

variable [IsTopologicalGroup G] (H : Stratified e δ i c)
    [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsHaarMeasure μ] {K : Set G}

include H in
private theorem ibp_on (hK : IsCompact K) (hf : smooth e f) (hψ : smooth e ψ)
    (h : tsupport ψ ⊆ K) :
    (∫ z in K, field e Y f z * ψ z ∂μ) = -∫ z in K, f z * field e Y ψ z ∂μ := by
  have prod : smooth e (fun x => f x * ψ x) := ContDiff.mul hf hψ
  have supp : tsupport (fun x => f x * ψ x) ⊆ K := tsupport_mul_subset_right.trans h
  have cp := hK.of_isClosed_subset (isClosed_tsupport _) supp
  have zero : (∫ z in K, field e Y (fun x => f x * ψ x) z ∂μ) = 0 := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans
      (Forms.integral_field_zero H μ prod cp Y)
    exact fun z hz => image_eq_zero_of_notMem_tsupport
      (fun hx => hz (supp (field_support H.smooth prod Y hx)))
  simp_rw [field_product Y H.smooth hf hψ] at zero
  apply eq_neg_of_add_eq_zero_left
  rw [← integral_add]
  · exact zero
  · exact ((hf.field H.smooth Y).continuous.mul hψ.continuous).continuousOn.integrableOn_compact hK
  · exact (hf.continuous.mul (hψ.field H.smooth Y).continuous).continuousOn.integrableOn_compact hK

include H in
theorem heat_adjoint (hK : IsCompact K) (hf : smooth e f) (hψ : smooth e ψ)
    (h : tsupport ψ ⊆ K) :
    (∫ z in K, heatRow e Y I X f z * ψ z ∂μ) =
      ∫ z in K, f z * heatRow e (-Y) I X ψ z ∂μ := by
  have neg (z : G) : field e (-Y) ψ z = -field e Y ψ z := map_neg _ _
  have P (j : ι) := ((hf.field H.smooth (X j)).field H.smooth (X j)).continuous
  have Q (j : ι) := ((hψ.field H.smooth (X j)).field H.smooth (X j)).continuous
  simp_rw [heatRow,neg,add_mul,mul_add,Finset.sum_mul,Finset.mul_sum,mul_neg]
  rw [integral_add,integral_add]
  · rw [integral_neg,ibp_on Y H μ hK hf hψ h]
    congr 1
    rw [integral_finsetSum,integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [ibp_on (X j) H μ hK (hf.field H.smooth _) hψ h,
        ibp_on (X j) H μ hK hf (hψ.field H.smooth _)
          ((field_support H.smooth hψ _).trans h),neg_neg]
    · exact fun j _ => (hf.continuous.mul (Q j)).continuousOn.integrableOn_compact hK
    · exact fun j _ => ((P j).mul hψ.continuous).continuousOn.integrableOn_compact hK
  · exact (hf.continuous.mul (hψ.field H.smooth Y).continuous).neg.continuousOn.integrableOn_compact hK
  · exact (continuous_finsetSum _ fun j _ => hf.continuous.mul (Q j)).continuousOn.integrableOn_compact hK
  · exact ((hf.field H.smooth Y).continuous.mul hψ.continuous).continuousOn.integrableOn_compact hK
  · exact (continuous_finsetSum _ fun j _ => (P j).mul hψ.continuous).continuousOn.integrableOn_compact hK

include H in
theorem energy_identity (hK : IsCompact K) (hf : smooth e f) (hψ : smooth e ψ)
    (h : tsupport ψ ⊆ K) :
    2 * (∫ z in K, ψ z * spatialSq e I X f z ∂μ) =
      ∫ z in K, f z ^ 2 * heatRow e (-Y) I X ψ z -
        2 * ψ z * f z * heatRow e Y I X f z ∂μ := by
  have sqf : smooth e (fun x => f x * f x) := ContDiff.mul hf hf
  have id (z : G) : heatRow e Y I X (fun x => f x * f x) z * ψ z =
      2 * (ψ z * spatialSq e I X f z) + 2 * ψ z * f z * heatRow e Y I X f z := by
    rw [heat_square Y I X H.smooth hf]
    ring
  have eq := heat_adjoint Y I X H μ hK sqf hψ h
  simp_rw [id,← pow_two] at eq
  have a : Continuous (fun z => 2 * ψ z * f z * heatRow e Y I X f z) :=
    ((continuous_const.mul hψ.continuous).mul hf.continuous).mul (heat_cont _ _ _ H.smooth hf)
  rw [integral_sub]
  · rw [integral_add,integral_const_mul] at eq
    · exact eq_sub_of_add_eq eq
    · exact (continuous_const.mul (hψ.continuous.mul
        (spatial_cont _ _ H.smooth hf))).continuousOn.integrableOn_compact hK
    · exact a.continuousOn.integrableOn_compact hK
  · exact ((hf.continuous.pow 2).mul (heat_cont _ _ _ H.smooth hψ)).continuousOn.integrableOn_compact hK
  · exact a.continuousOn.integrableOn_compact hK

end QINilpotent.PaperI.Estimates.Heat.Energy
