module

public import QINilpotent.PaperI.RowCosts.Segment

/-! Polynomial growth of a forward increment and of all of its finite moments. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {s : Rows e V} (R : Parallel e s)
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Action G (Hilbert μ)} (T : Spatial S) (strong : S.Strong)
    {α : L →ₗ[ℝ] V →ₗ[ℝ] Hilbert μ} (mom : ∀ a v, PolyMoments μ (α a v))
    {p : ℝ≥0∞}

include R T strong mom

omit [IsProbabilityMeasure μ] in
theorem forward_level {x : L} {k : ℕ} (stop : (-s.s x)^k = 0)
    (v : V) {r t : ℝ} (hr : 1 ≤ r) (ht : |t| ≤ r) (hp : 1 ≤ p) (he : p ≠ ∞) :
    R.c α S (e.exp (t • x)) v ∈ Level μ p (rayConstant α s x v k p * r^k) := by
  rw [Parallel.c,e.exp.symm_apply_apply,intervalIntegral.integral_of_le zero_le_one]
  have hc := R.cont_along strong α (t • x) v
  have hh := (level_convex hp).set_average_mem level_closed
    (μ := volume) (t := Ioc (0 : ℝ) 1) (by simp) (by simp)
    (f := R.along α S (t • x) v)
    (s := Level μ p (rayConstant α s x v k p * r^k)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have ha := mem_level (along_all R T mom stop v t u p he)
      exact ha.trans (ENNReal.ofReal_le_ofReal (along_bound R T mom stop hr ht hu v hp he)))
    ((hc.intervalIntegrable _ _).1)
  simpa [setAverage_eq,Measure.real] using hh

omit [IsProbabilityMeasure μ] in
theorem forward_power {x : L} {k : ℕ} (stop : (-s.s x)^k = 0) (v : V) :
    RayPower e (fun g p => size p (R.c α S g v)) x k := by
  have hk := ray_allowance (s := s) mom x v k
  refine ⟨_,hk,fun r hr t ht p hp he => ?_⟩
  rw [Real.rpow_natCast]
  exact level_le (forward_level R T strong mom stop v hr ht (le_trans (by norm_num) hp) he)
    (mul_nonneg (hk.nonneg p) (by positivity))

theorem forward_all (g : G) (v : V) : All (R.c α S g v) := by
  obtain ⟨a,rfl⟩ := e.exp.surjective g
  obtain ⟨k,hk⟩ := (s.nil a).neg
  intro p hp
  rcases le_total 1 p with he | he
  · have h := level_finite (forward_level R T strong mom hk v (r := 1) le_rfl
      (t := 1) (by simp) he hp)
    rwa [one_smul] at h
  · exact (Lp.memLp _).mono_exponent (he.trans (by norm_num))

end QINilpotent.PaperI.Scaling
