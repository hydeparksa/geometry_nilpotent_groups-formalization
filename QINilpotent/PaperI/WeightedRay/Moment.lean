module

public import QINilpotent.PaperI.WeightedRay.Target

/-! Intrinsic scaling along a fixed exponential ray in any lower central term. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c} (P : Split C) {j : ℕ} {x : L}
variable {Ω R M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart R M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
    [FiniteDimensional ℝ L] {F : Cocycle μ G d} {Φ : L → M}
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {P Q} (s : F.Limit P Q Φ)

include s

omit [FiniteDimensional ℝ M] [IsProbabilityMeasure μ] in
theorem ray_moments (h : x ∈ series C j) :
    MomentLimit μ atTop (fun n ω => Q.dil (dy n)
      (F.b (e.exp ((radius n)^(j+1) • x)) ω)) (Φ (P.pr j x)) := by
  apply (s.along tendsto_id (weighted_ray P h)).congr
  exact Eventually.of_forall fun n => Eventually.of_forall fun ω => by
    simp only [Cocycle.scaled,Cocycle.arg,id,Split.inv_cancel _ (dy_pos _).ne']

theorem first_moments (x : L) :
    MomentLimit μ atTop (fun n ω => dy n • Q.project 0
      (F.b (e.exp (radius n • x)) ω)) (Q.project 0 (Φ (P.pr 0 x))) := by
  apply ((ray_moments s (x := x) (j := 0) Submodule.mem_top).linear (Q.project 0)).congr
  exact Eventually.of_forall fun n => Eventually.of_forall fun ω => by
    apply Subtype.ext
    simp only [Split.project_val,Split.pr_dil,zero_add,pow_one,Submodule.coe_smul_of_tower]

theorem projected_ray (h : x ∈ series C j) (q : M →ₗ[ℝ] Z)
    (kills : ∀ y ∈ series D (j+1), q y = 0) :
    Tendsto (fun z : ℕ × Ω => dy z.1 ^ (j+1) • q
      (F.b (e.exp ((radius z.1)^(j+1) • x)) z.2)) (samples μ)
      (𝓝 (q (Q.pr j (Φ (P.pr j x))))) := by
  have t := (dy_small.comp (sample_index μ)).prodMk_nhds (ray_moments s h).samples
  rw [← lowerReading_zero Q q kills]
  apply (((lowerReading_continuous Q q j).tendsto _).comp t).congr'
  exact Eventually.of_forall fun z => lowerReading_dil Q q kills _ _

end QINilpotent.PaperI.Geometry
