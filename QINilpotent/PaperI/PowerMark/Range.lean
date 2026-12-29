module

public import QINilpotent.PaperI.PowerMark.Direction

/-! A spanning physical list projects onto the entire inner subgroup. Its pullback therefore preserves exactly the required notion of centring. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {G L ι : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {w : ι → L}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ L] {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    (H : Stratified e δ i c) [Fintype ι] (v : Basis ι ℝ V)
variable {A M : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart A M} {m : ℕ} (C : CentralFiltration d m)
    {r : G →* A} {X : ι → M}
    (phys : ∀ j, ∀ t : ℝ, r (e.exp (t • i (v j))) = d.exp (t • X j))
    {N : Submodule ℝ M} {J : Subgroup A} (g : d.matches J N)

include H v in
theorem travel_induction {P : G → Prop} (one : P 1)
    (step : ∀ x, P x → ∀ j, ∀ t : ℝ, P (x * e.exp (t • i (v j)))) (x : G) : P x := by
  have hx : x ∈ reachable e (fun j => i (v j)) := by
    rw [reach_top H v]; exact Subgroup.mem_top _
  obtain ⟨n,hx⟩ := hx
  induction n generalizing x with
  | zero =>
    rw [pow_zero] at hx
    rwa [show x = 1 from hx]
  | succ n ih =>
    rw [pow_succ] at hx
    obtain ⟨y,hy,z,hz,rfl⟩ := hx
    rcases hz with rfl | hz
    · change P (y*1); rw [mul_one]; exact ih _ hy
    obtain ⟨j,t,_,rfl⟩ := mem_iUnion.mp hz
    exact step y (ih _ hy) j t

include phys g

include H in
omit [IsTopologicalGroup A] [FiniteDimensional ℝ M] in
theorem hom_in (hx : ∀ j, X j ∈ N) (x : G) : r x ∈ J := by
  refine travel_induction H v (P := fun y => r y ∈ J)
    (by rw [map_one]; exact J.one_mem) ?_ x
  intro y hy j t
  rw [map_mul,phys]
  exact J.mul_mem hy ((g _).mpr (N.smul_mem t (hx j)))

include C in
omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [Fintype ι] in
theorem covers (span : N ≤ Submodule.span ℝ (range X)) : J ≤ r.range := by
  have first : N ≤ d.directions r.range :=
    span.trans (Submodule.span_le.mpr (by
      rintro _ ⟨j,rfl⟩
      exact ExpChart.mem_directions _ _ fun t => ⟨_,phys j t⟩))
  intro x hx
  obtain ⟨y,rfl⟩ := d.exp.surjective x
  exact C.exp_direction (first ((g _).mp hx))

end QINilpotent.PaperI.Powers
