module

public import QINilpotent.PaperII.Variation.Distribution

/-! The horizontal differential of the displacement distribution
differs from a horizontal vector by one explicit error term. It
contains both the displacement and the horizontal gradient. -/
@[expose] public section
namespace QINilpotent.PaperII.Variation
open Module NNReal MeasureTheory Filter Topology Metric Set Weak Cartan
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    {Ω : Set G} [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {F : G → G} {k : G → L}
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]

open Stratified

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V] [LocallyCompactSpace G] [IsIsometricSMul G G] in
theorem offset_at {x : G} (v : V) (hx : pansuAt D F x) :
    HasDerivAt (Stratified.along e (i v) (H.offset F) x) ((H.pansuBlock F x - (LinearMap.id : V →ₗ[ℝ] V)) v) 0 := by
  have a := Energy.offset_deriv H (x := x) (t := 0) (F := F) v (by simpa only
    [zero_smul,e.zero,mul_one] using hx)
  simpa only [zero_smul,e.zero,mul_one] using! a

theorem weak_offset (hf : LocallyLipschitz F) (v : V) :
    weakAlong μ e (i v) (H.offset F) (fun x => Energy.gradient H F x v) :=
  H.weak_of_lines μ v (H.offset_local hf) ((H.ae_pansu μ hf).mono fun _ hx => offset_at H v hx)

noncomputable def defect (F : G → G) (v : V) (x : G) :=
  (e.psi (Stratified.displacement e F x) - ContinuousLinearMap.id ℝ L) (i (Energy.gradient H F x v))

theorem tested_error (hf : LocallyLipschitz F) (ζ : Test e Ω) (v : V) :
    differential H (distribution μ e Ω (H.displacement_local hf).continuous) ζ (i v) -
      i (∫ x, ζ.val x • Energy.gradient H F x v ∂μ) =
      ∫ x, ζ.val x • defect H F v x ∂μ := by
  let ψ : Kernel e := ⟨ζ.val,test_smooth ζ,test_compact ζ,subset_univ _⟩
  let k := Stratified.displacement e F
  let I := i.toContinuousLinearMap
  have hk : Continuous k := (H.displacement_local hf).continuous
  obtain ⟨ic,eq⟩ := H.weak_contact μ hf v ψ
  have ik := test_smul_int μ ζ hk
  have iv := (weak_offset H μ hf v ψ).1
  have m : i (∫ x, ζ.val x • Energy.gradient H F x v ∂μ) =
      ∫ x, I (ζ.val x • Energy.gradient H F x v) ∂μ := (I.integral_comp_comm iv).symm
  rw [differential_apply,distribution_apply,distribution_apply,m,← (e.ad (i v)).integral_comp_comm ik]
  change -(∫ x, field e (i v) ψ.val x • k x ∂μ) + _ - _ = _
  rw [← eq,← integral_add ic ((e.ad (i v)).integrable_comp ik)]
  refine (integral_sub (ic.add ((e.ad (i v)).integrable_comp ik)) (I.integrable_comp iv)).symm.trans ?_
  refine integral_congr_ae ((H.ae_pansu μ hf).mono fun x hx => ?_)
  have d : H.du F v x = i (Energy.gradient H F x v) :=
    congrArg i (offset_at H v hx).deriv
  have li (u : V) : I u = i u := rfl
  simp only [Pi.add_apply,contactValue,d,defect,ψ,k,map_smul,li,smul_apply,
    sub_apply,ContinuousLinearMap.id_apply,smul_add,smul_sub,ExpChart.ad_skew H.smooth (i v)]
  abel

end QINilpotent.PaperII.Variation
