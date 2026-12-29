module

public import QINilpotent.PaperI.MovingInput.Project

/-! The actual logarithm and the lifted horizontal path have coupled increments on every subword. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
variable {X W V : Type*} [Group X] [MetricSpace X] [IsTopologicalGroup X] [IsIsometricSMul X X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {a : ExpChart X W} {i : V →ₗ[ℝ] W} {δ : Dilations X} {n : ℕ}
    (S : Stratified a δ i n)
attribute [local instance] gradedMetric graded_left
variable {β : V →ₗ[ℝ] Q.Layer 0} {γ : X →* Q.Point}
    (hg : Flow.Graded Q.chart (Q.Layer 0).subtype a i γ β)

variable {p : X → V} {z : X → H} {K : ℝ≥0}

noncomputable def actualLog (d : ExpChart H M) (z : X → H) (w : List V) :=
  d.exp.symm (z (wordPoint S w))

omit [FiniteDimensional ℝ V] [IsIsometricSMul X X] in
theorem first_difference (x y : H) :
    Q.project 0 (d.exp.symm (x⁻¹*y)) =
      Q.project 0 (d.exp.symm y) - Q.project 0 (d.exp.symm x) := by
  have he : d.exp.symm (x⁻¹*y) = d.product (-d.exp.symm x,d.exp.symm y) := by
    simp [ExpChart.product,d.neg]
  rw [he,abelian_product D (Q.project 0) Q.ordinary.kill,map_neg,neg_add_eq_sub]

include hg in
theorem lift_coupled (K : ℝ≥0) (B : ℝ) (hb : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : X → V} {z : X → H}, LipschitzWith K p →
      z 1 = 1 → (∀ u, Q.project 0 (d.exp.symm (z u)) = β (p u)) →
      (∀ u w, extent Q ((z u)⁻¹ * z (u * wordPoint S w)) ≤ B * (wordCost w + 1)) →
      Coupled Q S C (actualLog S d z) (liftLog Q S γ p) := by
  obtain ⟨J,hJ,h⟩ := travel_extent Q S hg K
  refine ⟨B+J,by positivity,?_⟩
  intro p z hp hz proj bound
  refine ⟨by positivity,?_,?_⟩
  · have hd : d.exp.symm 1 = 0 := d.exp.symm_apply_eq.mpr d.zero.symm
    have hq : Q.chart.exp.symm 1 = 0 := Q.chart.exp.symm_apply_eq.mpr Q.chart.zero.symm
    simp only [actualLog,liftLog,wordPoint,travel,hz,map_one,hd,hq,and_self]
  · intro w u v div
    let x := wordPoint S u
    let f (z : X) := p (x*z)
    have hf : LipschitzWith K f := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      simpa only [f,dist_mul_left] using hp.dist_le_mul (x*a) (x*b)
    refine ⟨d.exp.symm ((z x)⁻¹*z (x*wordPoint S v)),liftLog Q S γ f v,?_,
      travel_cut Q S hp div,?_,?_,?_⟩
    · simp [actualLog,div.point,x,ExpChart.product]
    · exact (bound _ v).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hJ) (add_nonneg (cost_nonneg v) zero_le_one))
    · exact (h hf v).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hb) (add_nonneg (cost_nonneg v) zero_le_one))
    · suffices Q.project 0 (d.exp.symm ((z x)⁻¹*z (x*wordPoint S v))) =
          Q.project 0 (liftLog Q S γ f v) from congrArg Subtype.val this
      rw [first_difference,proj,proj,travel_first_block Q S hg hf,map_sub]
      simp only [f,mul_one]

end QINilpotent.PaperI.Moving
