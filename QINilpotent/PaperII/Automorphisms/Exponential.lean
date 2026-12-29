module

public import QINilpotent.PaperII.Variation.Leibniz
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The one-parameter group of a graded derivation. To verify
bracket preservation, transport the bracket of two moving vectors
back to time zero. Its derivative vanishes by the derivation rule. -/
@[expose] public section
namespace QINilpotent.PaperII.Variation
open Module NNReal MeasureTheory Filter Topology Metric Set Cartan NormedSpace
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    {A : L →L[ℝ] L}

noncomputable def flow (A : L →L[ℝ] L) (s : ℝ) := exp (s • A)

omit [FiniteDimensional ℝ L] in
theorem flow_zero (A : L →L[ℝ] L) : flow A 0 = ContinuousLinearMap.id ℝ L := by
  rw [flow,zero_smul,exp_zero]
  rfl

theorem flow_deriv (A : L →L[ℝ] L) (t : ℝ) :
    HasDerivAt (flow A) (A.comp (flow A t)) t := hasDerivAt_exp_smul_const' A t

theorem flow_cont (A : L →L[ℝ] L) : Continuous (flow A) :=
  continuous_iff_continuousAt.mpr fun t => (flow_deriv A t).continuousAt

theorem flow_deriv_zero (A : L →L[ℝ] L) : HasDerivAt (flow A) A 0 := by
  have d := flow_deriv A 0
  rw [flow_zero] at d
  exact d

theorem flow_inverse (A : L →L[ℝ] L) (t : ℝ) (x : L) : flow A t (flow A (-t) x) = x := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (L →L[ℝ] L)
  have comm : Commute (t • A) ((-t) • A) := ((Commute.refl A).smul_left _).smul_right _
  change (exp (t • A) * exp ((-t) • A)) x = _
  rw [← exp_add_of_commute comm,← add_smul,add_neg_cancel,zero_smul,exp_zero]
  rfl

theorem flow_vector (A : L →L[ℝ] L) (t : ℝ) (x : L) :
    HasDerivAt (fun s => flow A s x) (A (flow A t x)) t :=
  (ContinuousLinearMap.apply ℝ L x).hasFDerivAt.comp_hasDerivAt t (flow_deriv A t)

theorem flow_reverse (A : L →L[ℝ] L) (t : ℝ) :
    HasDerivAt (fun s => flow A (-s)) (-((flow A (-t)).comp A)) t := by
  have d := (hasDerivAt_exp_smul_const A (-t)).scomp (h := fun s : ℝ => -s) t
    (hasDerivAt_id' t).neg
  rw [neg_smul,one_smul] at d
  exact d

theorem GradedDerivation.flow_bracket (h : GradedDerivation e i A) (t : ℝ) (x y : L) :
    flow A t (e.ad x y) = e.ad (flow A t x) (flow A t y) := by
  let f := fun s => flow A (-s) (e.ad (flow A s x) (flow A s y))
  have der (s : ℝ) : HasDerivAt f 0 s := by
    have d := (flow_reverse A s).clm_apply
      ((e.ad.hasFDerivAt.comp_hasDerivAt s (flow_vector A s x)).clm_apply (flow_vector A s y))
    simp only [Function.comp_apply] at d
    rw [neg_apply,ContinuousLinearMap.comp_apply,← h.leibniz,neg_add_cancel] at d
    exact d
  have eq := is_const_of_deriv_eq_zero (fun s => (der s).differentiableAt)
    (fun s => (der s).deriv) 0 t
  simp only [f,neg_zero,flow_zero,ContinuousLinearMap.id_apply] at eq
  rw [eq,flow_inverse]

end QINilpotent.PaperII.Variation
