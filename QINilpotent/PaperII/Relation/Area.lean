module

public import QINilpotent.PaperII.Assignment.Detection
public import QINilpotent.PaperII.Euler.Exterior

/-! An alternating product of two real covectors. We use
complex-valued real linear functionals on two-forms as the model
of complex bivectors. -/
@[expose] public section
namespace QINilpotent.PaperII.Relation
open Module Filter Topology Set Metric Weak Forms MeasureTheory NNReal
open MeasureTheory.Measure (IsHaarMeasure)
open scoped ContDiff

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ξ η ζ : V →L[ℝ] ℝ} {C : Form V 2 →L[ℝ] ℂ}

noncomputable def cov (ξ : V →L[ℝ] ℝ) : Form V 1 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) ξ

noncomputable def area (ξ η : V →L[ℝ] ℝ) : Form V 2 :=
  wedge ξ (cov η)

theorem area_apply (ξ η : V →L[ℝ] ℝ) (v : Fin 2 → V) :
    area ξ η v = ξ (v 0) * η (v 1) - ξ (v 1) * η (v 0) := by
  rw [area,wedge_apply,Fin.sum_univ_two]
  change (-1 : ℤ)^0 • (ξ (v 0) * η (v 1)) + (-1 : ℤ)^1 • (ξ (v 1) * η (v 0)) = _
  simp [sub_eq_add_neg]

theorem area_skew (ξ η : V →L[ℝ] ℝ) : area ξ η = -area η ξ := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [neg_apply,area_apply,area_apply]
  ring

theorem area_pull (ξ η : V →L[ℝ] ℝ) (A : W →L[ℝ] V) :
    (area ξ η).compContinuousLinearMap A = area (ξ.comp A) (η.comp A) := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,area_apply,area_apply]
  rfl

theorem area_add (ξ η ζ : V →L[ℝ] ℝ) :
    area ξ (η + ζ) = area ξ η + area ξ ζ := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [add_apply,area_apply]
  ring

theorem area_smul (ξ η : V →L[ℝ] ℝ) (r : ℝ) :
    area ξ (r • η) = r • area ξ η := by
  rw [area,show cov (r • η) = r • cov η from rfl,wedge_smul_right]
  rfl

theorem area_cont [FiniteDimensional ℝ V] : Continuous (fun p : (V →L[ℝ] ℝ) × (V →L[ℝ] ℝ) => area p.1 p.2) := by
  have t : Continuous (fun ξ : V →L[ℝ] ℝ => cov ξ) := by
    let F : (V →L[ℝ] ℝ) →ₗ[ℝ] Form V 1 := ⟨⟨cov,fun _ _ => rfl⟩,fun _ _ => rfl⟩
    exact F.continuous_of_finiteDimensional
  exact wedge_cont.comp (continuous_fst.prodMk (t.comp continuous_snd))

end QINilpotent.PaperII.Relation
