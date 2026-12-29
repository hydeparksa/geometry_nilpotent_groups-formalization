module

public import QINilpotent.PaperI.RowCosts.Forward

/-! An explicit polynomial bound on the transported velocity along a single ray. -/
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

noncomputable def rayConstant (α : L →ₗ[ℝ] V →ₗ[ℝ] Hilbert μ)
    (s : Rows e V) (x : L) (v : V) (k : ℕ) (p : ℝ≥0∞) :=
  ∑ j ∈ Finset.range k, size p (α x (rowTerm s x v j))

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ V] in
include mom in
theorem ray_allowance (x : L) (v : V) (k : ℕ) :
    Allowance (rayConstant α s x v k) :=
  Allowance.sum (K := fun j p => size p (α x (rowTerm s x v j)))
    fun _ _ => (mom _ _).allowance

variable {x : L} {k : ℕ} (stop : (-s.s x)^k = 0)
    {t r u : ℝ} (hr : 1 ≤ r) (ht : |t| ≤ r) (hu : u ∈ Ioc (0:ℝ) 1) (v : V)

include mom T stop

omit [IsProbabilityMeasure μ] in
theorem along_all (t u : ℝ) : All (R.along α S (t • x) v u) := by
  unfold Parallel.along
  apply T.all
  rw [smul_smul,row_series R stop,map_smul α,LinearMap.smul_apply,map_sum]
  apply All.smul
  apply All.sum
  intro i _
  rw [map_smul]
  exact All.smul (mom _ _).all _

include hr ht hu in
omit [IsProbabilityMeasure μ] in
theorem along_bound (hp : 1 ≤ p) (he : p ≠ ∞) :
    size p (R.along α S (t • x) v u) ≤ rayConstant α s x v k p * r^k := by
  rw [Parallel.along,T.size_eq,smul_smul,row_series R stop,map_smul α,
    LinearMap.smul_apply,map_sum,size_smul,rayConstant,Finset.sum_mul]
  have h (j : ℕ) : All (α x ((u*t)^j • rowTerm s x v j)) := by
    rw [map_smul]
    exact All.smul (mom _ _).all _
  refine (mul_le_mul_of_nonneg_left (size_sum hp he (fun j _ => h j)) (abs_nonneg t)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [map_smul,size_smul,abs_pow,← mul_assoc,mul_comm _ (r^k)]
  have hh : |u*t| ≤ r := by
    rw [abs_mul,abs_of_pos hu.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans ht
  apply mul_le_mul_of_nonneg_right _ (positive _ _)
  have hr' : 0 ≤ r := by linarith
  refine (mul_le_mul ht (pow_le_pow_left₀ (abs_nonneg _) hh j) (by positivity) hr').trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ hr (Finset.mem_range.mp hj)

end QINilpotent.PaperI.Scaling
