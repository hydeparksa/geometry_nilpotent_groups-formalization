module

public import QINilpotent.PaperI.ScaleDyadic.First

/-! The rescaled cocycle in adapted coordinates on both groups. -/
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

noncomputable def arg (t : ℝ) (x : L) := e.exp (P.dil t⁻¹ x)

noncomputable def scaled (t : ℝ) (x : L) (ω : Ω) :=
  Q.dil t (F.b (arg P t x) ω)

omit [FiniteDimensional ℝ L] [IsProbabilityMeasure μ] in
theorem scaled_mem (t : ℝ) (x : L) : HasMoments μ (F.scaled P Q t x) :=
  (F.moments _).linear _

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ M] in
theorem arg_prod {t : ℝ} (ht : t ≠ 0) (x y : L) :
    arg P t (P.prod t x y) = arg P t x * arg P t y := by
  simp only [arg,P.prod_inv ht,P.inv_cancel ht,ExpChart.product,e.exp.apply_symm_apply]

omit [IsProbabilityMeasure μ] in
theorem scaled_prod {t : ℝ} (ht : t ≠ 0) (x y : L) :
    F.scaled P Q t (P.prod t x y) =ᵐ[μ] fun ω =>
      Q.prod t (F.scaled P Q t x ω) (F.scaled P Q t y (F.shift (arg P t x) ω)) := by
  filter_upwards [F.rule (arg P t x) (arg P t y)] with ω he
  simp only [scaled,arg_prod P ht,he,Q.prod_scale ht]

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ M] [FiniteDimensional ℝ L] in
theorem scaled_ray (x : L) (n : ℕ) :
    F.scaled P Q (dy n) (P.pr 0 x) = F.ray Q e n (P.pr 0 x) := by
  funext ω
  simp only [scaled,arg,Split.dil_pr,zero_add,pow_one,dy,inv_inv,ray,atRay]

end Cocycle

end QINilpotent.PaperI.Scaling
