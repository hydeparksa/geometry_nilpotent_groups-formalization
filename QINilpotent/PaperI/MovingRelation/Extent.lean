module

public import QINilpotent.PaperI.MovingRelation.Size

/-! A cubic relation of the common graded law lands in the fourth term of the source. Its extent is sublinear at the base scale. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
variable {X W V : Type*} [Group X] [MetricSpace X] [IsTopologicalGroup X] [IsIsometricSMul X X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {a : ExpChart X W} {i : V →ₗ[ℝ] W} {δ : Dilations X} {n : ℕ}
    (S : Stratified a δ i n)

variable {ρ : X →* G} (hc : Continuous ρ)
attribute [local instance] gradedMetric graded_left
variable {β : V →ₗ[ℝ] Q.Layer 0} {γ : X →* Q.Point}
    (hg : Flow.Graded Q.chart (Q.Layer 0).subtype a i γ β)
variable (Φ : Identification P Q)
    (mark : ∀ v, Φ.map (P.pr 0 (e.exp.symm (ρ (S.horizontal.lift v)))) = (β v).val)
variable (q : W →ₗ[ℝ] M)
    (read : ∀ x ∈ stratum a i 2, q x = a.logHom Q.chart γ hg.cont x)

include hc hg mark read in
theorem cubic_extent :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, 1 ≤ r → ∀ w, wordCost w ≤ r →
      a.exp.symm (wordPoint S w) ∈ relators a i q →
      extent P (ρ (wordPoint S w)) ≤ B * r^(3/4:ℝ) := by
  obtain ⟨L,hL⟩ := lift_bound S.horizontal
  obtain ⟨J,hJ⟩ := layer_bound S 2
  let T := a.logHom e ρ hc
  obtain ⟨B,hB,h⟩ := fourth_extent P (‖T‖ * (J * (L:ℝ)^3))
  refine ⟨B,hB,fun r hr w hw rel => ?_⟩
  let x := a.exp.symm (wordPoint S w)
  have he : T x = e.exp.symm (ρ (wordPoint S w)) := by
    rw [show T = a.logHom e ρ hc from rfl,ExpChart.logHom_apply]
    simp only [x,a.exp.apply_symm_apply]
  rw [extent,← he]
  refine h r hr _ (next_series P Q S hc hg Φ mark rel.1 ?_) ?_
  · rw [← read _ rel.1]
    exact rel.2
  · have size : ‖x‖ ≤ (J:ℝ)*(L*r)^3 := by
      have hh := hJ (wordPoint S w)
      rw [S.layer_eq rel.1,dist_comm] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg
        ((word_bound S hL w).trans (mul_le_mul_of_nonneg_left hw L.coe_nonneg)) 3)
          J.coe_nonneg)
    exact (T.le_opNorm x).trans ((mul_le_mul_of_nonneg_left size (norm_nonneg T)).trans_eq
      (by ring))

end QINilpotent.PaperI.Moving
