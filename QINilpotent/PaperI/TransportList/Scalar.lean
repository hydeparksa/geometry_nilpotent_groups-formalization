module

public import QINilpotent.PaperI.TransportCocycle.Data
public import QINilpotent.PaperI.ScaleSmall.LittleAll
public import QINilpotent.PaperI.PowerMark.Range

/-! Physical scalar increments on a list. The trivial first power bound is enough for rows absent from the area. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)} {J : Subgroup G} [J.Normal]
    {X Y : L} (P : Spatial S) (strong : S.Strong) (law : smoothLaw e)
variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {x y z : Values U (Hilbert μ)} {B : U →ₗ[ℝ] Dual ℝ U}
    {u v : ℕ → Values U (Hilbert μ)} {cost : Dual ℝ U → ℝ → Prop}
variable [FiniteDimensional ℝ U] {r : Coeff e U} {R : Parallel e r.rows}
    {F : L →ₗ[ℝ] Values U (Hilbert μ)}
    {D : Submodule ℝ L}
open Transfer

variable {A : Type*} [Group A] [MetricSpace A] {π : A →* G}
    (good : ∀ X, Well (F X))

include P strong good

omit [IsTopologicalGroup G] [FiniteDimensional ℝ U] in
theorem scalar_regular [LocallyCompactSpace A] (hc : Continuous π) (l : Dual ℝ U) :
    Areas.Regular (scalar e S F l ∘ π) := by
  classical
  have ha (X : L) : All (F.flip l X) := (good X l).all
  refine Areas.Regular.of_continuous ((integral_continuous strong).comp hc) fun x => ?_
  obtain ⟨B,hB,hx⟩ := exists_compact_mem_nhds x
  have m (p : ℝ≥0∞) : ∃ K : ℝ, 2 ≤ p → p ≠ ∞ →
      ∀ g ∈ B, size p (scalar e S F l (π g)) ≤ K := by
    by_cases h : 2 ≤ p ∧ p ≠ ∞
    · obtain ⟨K,b⟩ := Scaling.compact_bound (e := e) P strong ha (hB.image hc) p h.1 h.2
      exact ⟨K,fun _ _ g hg => b _ (mem_image_of_mem π hg)⟩
    exact ⟨0,fun hp ht => (h ⟨hp,ht⟩).elim⟩
  choose K k using m
  exact ⟨K,(show ∀ᶠ g in 𝓝 x, g ∈ B from hx).mono fun g hg =>
    ⟨Scaling.integral_all P strong ha _,fun p hp ht => k p hp ht _ hg⟩⟩

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [FiniteDimensional ℝ U]
    [IsProbabilityMeasure μ] in
theorem scalar_ray (l : Dual ℝ U) (X : L) :
    RayPower e (fun x p => size p (scalar e S F l x)) X 1 := by
  have ha (Y : L) : All (F.flip l Y) := (good Y l).all
  refine ⟨_,(good X l).poly.allowance,fun r _ t ht p hp he => ?_⟩
  refine (Scaling.integral_bound P strong ha _ (le_trans (by norm_num) hp) he).trans ?_
  rw [e.exp.symm_apply_apply,map_smul,size_smul,Real.rpow_one,mul_comm]
  exact mul_le_mul_of_nonneg_left ht (positive _ _)

omit P strong good [MetricSpace A] [J.Normal] [FiniteDimensional ℝ L] [IsProbabilityMeasure μ] in
theorem InnerData.additive (h : InnerData R S F J D) (into : ∀ g, π g ∈ J) (l : Dual ℝ U) :
    Scaling.Additive (pull S π) (scalar e S F l ∘ π) := by
  intro g k
  simp only [Function.comp_apply,map_mul]
  rw [← h.restrict (J.mul_mem (into g) (into k)),h.coc,h.triv _ (J.inv_mem (into g)),
    h.restrict (into g),h.restrict (into k)]
  rfl

end QINilpotent.PaperI.Transport
