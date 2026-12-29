module

public import QINilpotent.PaperI.IntrinsicGrowth.Defect

/-! A linear bound at the first layer gives the correct power at every subsequent layer by bisection. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : I → ℝ}
    {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c} (P : Split C)
    [FiniteDimensional ℝ L] [IsProbabilityMeasure μ]
    (O : Bisection μ I) {x : I → Ω → L}
    (law : ∀ i, x i =ᵐ[μ] fun ω => e.product (O.before x i ω,O.after x i ω))
    (base : LocalGrowth μ O.size x)
    (first : Growth μ O.size 1 (fun i ω => P.pr 0 (x i ω)))

include law base first

theorem layer_power (k : ℕ) :
    Growth μ O.size (↑(k+1 : ℕ)) (fun i ω => P.pr k (x i ω)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simpa only [zero_add,Nat.cast_one] using first
    | succ k =>
      exact O.sew (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
        (base.linear _) (defect_power P O law ih)

theorem filtered_power {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    {j : ℕ} (q : L →ₗ[ℝ] Z) (kills : ∀ v ∈ series C j, q v = 0) :
    Growth μ O.size (j : ℝ) (fun i ω => q (x i ω)) := by
  have g : Growth μ O.size (j : ℝ) (fun i ω => P.head j (x i ω)) := by
    simp only [← P.sum_lt]
    exact power_sum (Finset.range j) (x := fun k i ω => P.pr k (x i ω))
      fun k hk => (layer_power P O law base first k).raise
        (Nat.cast_le.mpr (Finset.mem_range.mp hk))
  apply (g.linear q).congr
  exact fun i => Eventually.of_forall fun ω => by
    have e := kills _ (P.above j (x i ω))
    rw [map_sub] at e
    exact (sub_eq_zero.mp e).symm

end QINilpotent.PaperI.Geometry
