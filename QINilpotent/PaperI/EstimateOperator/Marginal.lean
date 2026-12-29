module

public import QINilpotent.PaperI.EstimateOperator.Change

/-! Differential operators commute with integration over the parameter of
a joint Schwartz kernel. The compact time average below is one application. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

namespace Operator
open FreeAlgebra (lift lift_ι_apply)
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c) {ι : Type*} (X : ι → L)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [μ.HasTemperateGrowth]

noncomputable def marginal (μ : Measure Y) [μ.HasTemperateGrowth]
    (F : 𝓢(L × Y, ℝ)) : 𝓢(L, ℝ) :=
  ((Rapid.unit F).integral μ).schwartz ()

omit [FiniteDimensional ℝ L] in
theorem marginal_apply (F : 𝓢(L × Y, ℝ)) (x : L) :
    marginal μ F x = ∫ y, F (x,y) ∂μ := rfl

omit [FiniteDimensional ℝ L] in
theorem marginal_add (F G : 𝓢(L × Y, ℝ)) :
    marginal μ (F+G) = marginal μ F + marginal μ G := by
  ext x
  exact integral_add ((Rapid.unit F).integrable μ () x)
    ((Rapid.unit G).integrable μ () x)

omit [FiniteDimensional ℝ L] in
theorem marginal_smul (t : ℝ) (F : 𝓢(L × Y, ℝ)) :
    marginal μ (t • F) = t • marginal μ F := by
  ext x
  exact integral_smul t (fun y => F (x,y))

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem joint_left (v : L) (F : 𝓢(L × Y, ℝ)) {s : Y → 𝓢(L, ℝ)}
    (hs : ∀ y x, F (x,y) = s y x) :
    ∃ G : 𝓢(L × Y, ℝ), ∀ y x, G (x,y) = leftS C v (s y) x := by
  let T := ContinuousLinearMap.inl ℝ L Y
  have p := ((ChartPolynomial.psi C v).comp
    (PolynomialMap.linear (LinearMap.fst ℝ L Y))).map T.toLinearMap
  let U := SchwartzMap.bilinLeftCLM ((ContinuousLinearMap.apply ℝ ℝ).flip)
    (polynomial_temperate p)
  refine ⟨U (SchwartzMap.fderivCLM ℝ _ _ F),fun y x => ?_⟩
  have d : HasFDerivAt (fun z => F (z,y)) ((fderiv ℝ F (x,y)).comp T) x :=
    (F.hasFDerivAt (x,y)).comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))
  rw [funext (hs y)] at d
  simp only [U, SchwartzMap.bilinLeftCLM_apply,SchwartzMap.fderivCLM_apply,
    leftS_apply,d.fderiv]
  rfl

theorem onS_marginal (P : Operator ι) (F : 𝓢(L × Y, ℝ)) {s : Y → 𝓢(L, ℝ)}
    (hs : ∀ y x, F (x,y) = s y x) :
    ∃ G : 𝓢(L × Y, ℝ), (∀ y x, G (x,y) = onS C X P (s y) x) ∧
      onS C X P (marginal μ F) = marginal μ G := by
  induction P using FreeAlgebra.induction generalizing F s with
  | grade0 t =>
    rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one]
    exact ⟨t • F,fun y x => congrArg (t • ·) (hs y x), (marginal_smul μ t F).symm⟩
  | grade1 i =>
    obtain ⟨G,hG⟩ := joint_left C (X i) F hs
    rw [onS_letter]
    refine ⟨G,hG,?_⟩
    ext x
    rw [leftS_marginal C μ (Rapid.unit F) (marginal_apply μ F),marginal_apply]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    change leftDeriv e (X i) (fun z => F (z,y)) x = G (x,y)
    rw [funext (hs y),hG,leftS_eq]
  | mul P Q ih jh =>
    obtain ⟨B,hB,b⟩ := jh F hs
    obtain ⟨D,hD,d⟩ := ih B (s := fun y => onS C X Q (s y)) hB
    rw [map_mul]
    exact ⟨D,hD,by rw [mul_apply_eq_comp,b,d]⟩
  | add P Q ih jh =>
    obtain ⟨B,hB,b⟩ := ih F hs
    obtain ⟨D,hD,d⟩ := jh F hs
    rw [map_add]
    refine ⟨B+D,fun y x => ?_,by rw [add_apply,b,d,marginal_add]⟩
    simp only [add_apply,hB,hD]

end Operator

end QINilpotent.PaperI.Estimates
