module

public import QINilpotent.PaperI.VariationContinuity.Local

/-! Apply the continuity criterion twice, first to each column of the middle reading and then to the top reading. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]

variable [IsIsometricSMul G G]
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : G → Z}{B : V ≃ₗ[ℝ] V}

theorem target_continuous {d : G → V →ₗ[ℝ] Z}
    (der : ∀ v, alongDeriv (targetFrame H.horizontal B) F v (fun x => d x v))
    (hd : ∀ v, Continuous (fun x => d x v)) : Continuous F := by
  let D' := fun x => ((d x).comp B.toLinearMap).toContinuousLinearMap
  refine primitive_continuous H (d := D') ?_ (fun v => hd (B v))
  intro v x s
  have g := der (B v) x s
  simp only [target_lift,map_smul,B.symm_apply_apply] at g
  exact g

theorem system_continuous {τ : Triple V Z} {u : G → V}
    {y : G → V →ₗ[ℝ] Z} {z : G → Z} (hu : Continuous u)
    (sys : HorizontalSystem (targetFrame H.horizontal B) τ u y z) :
    (∀ v, Continuous (fun x => y x v)) ∧ Continuous z := by
  have h (a : V) : Continuous (fun x => y x a) := by
    refine target_continuous H (d := fun x => -(τ.T a).flip (u x))
      (B := B) (sys.second a) (fun v => ?_)
    exact (((τ.T a v).continuous_of_finiteDimensional).comp hu).neg
  exact ⟨h,target_continuous H (d := fun x => -y x) (B := B) sys.third (fun a => (h a).neg)⟩

end QINilpotent.PaperI.Geometry.Variation
