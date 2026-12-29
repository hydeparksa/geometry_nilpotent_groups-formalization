module

public import QINilpotent.PaperI.ScaleLimit.Continuous

/-! Uniqueness of the strong limit gives a continuous homomorphism of graded groups. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ExpChart H M}

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace G] [IsTopologicalGroup G] {e : ExpChart G L}
    {m : ℕ} {D : CentralFiltration d m}
    [FiniteDimensional ℝ M] [IsProbabilityMeasure μ]

namespace Cocycle
variable (F : Cocycle μ G d) {c : ℕ} {C : CentralFiltration e c}
    (P : Split C) (Q : Split D)
variable [FiniteDimensional ℝ L]
variable {F P Q} {Φ : L → M} (s : F.Limit P Q Φ)
namespace Limit
include s

theorem prod (x y : L) : Φ (P.prod 0 x y) = Q.prod 0 (Φ x) (Φ y) := by
  have t : Tendsto (fun n => P.prod (dy n) x y) atTop (𝓝 (P.prod 0 x y)) :=
    ((P.cont_prod x y).tendsto 0).comp dy_small
  apply (s.along tendsto_id t).unique
  exact F.scale_mul P Q dy_small (Eventually.of_forall fun i => (dy_pos i).ne')
    (s.fixed x) (s.fixed y)

theorem zero : Φ 0 = 0 := by
  have eq := s.prod 0 0
  rw [P.prod_left,Q.double] at eq
  exact (left_eq_add.mp eq)

noncomputable def hom : P.Point →* Q.Point where
  toFun g := Q.chart.exp (Φ (P.chart.exp.symm g))
  map_one' := by rw [← P.chart.zero,P.chart.exp.symm_apply_apply,s.zero,Q.chart.zero]
  map_mul' := by
    intro x y
    obtain ⟨x,rfl⟩ := P.chart.exp.surjective x
    obtain ⟨y,rfl⟩ := P.chart.exp.surjective y
    simp only [P.chart_mul,P.chart.exp.symm_apply_apply,s.prod,Q.chart_mul]

theorem hom_continuous : Continuous s.hom :=
  Q.chart.exp.continuous.comp (s.continuous.comp P.chart.exp.symm.continuous)

noncomputable def linear : L →L[ℝ] M := P.chart.logHom Q.chart s.hom s.hom_continuous

theorem linear_apply (x : L) : s.linear x = Φ x := rfl

theorem bracket (x y : L) :
    Φ (P.br 0 x y) = Q.br 0 (Φ x) (Φ y) := by
  rw [← P.chart_ad,← Q.chart_ad]
  exact ExpChart.logHom_ad P.smooth Q.smooth s.hom s.hom_continuous x y

end Limit
end Cocycle

end QINilpotent.PaperI.Scaling
