module

public import QINilpotent.PaperI.InnerIncrement.Physical

/-! On rows fixed by a flow the increment is the ordinary integral along that flow. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Action G E}
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {s : Rows e V} (R : Parallel e s)

namespace Parallel
variable [CompleteSpace E] {α : L →ₗ[ℝ] V →ₗ[ℝ] E} (hS : S.Strong)
    (hc : ∀ a v, α a v ∈ (Space.fixed S ⊤).Wᗮ)
    {P : ℕ → Space S} (hP : Common e P)
    {p : ℕ → V →ₗ[ℝ] E} (hp : ∀ j v, s.Solves (P j) α (p j) v)

section
omit [CompleteSpace E]

theorem fixed_log (g : G) {v : V} (hv : s.s (e.exp.symm g) v = 0) : R.T g v = v := by
  simpa only [one_smul,e.exp.apply_symm_apply] using R.fixed_flow _ hv 1

theorem on_row (g : G) {v : V} (hv : s.s (e.exp.symm g) v = 0) :
    R.c α S g v = Scalar.integral e S (α.flip v) g := by
  have ht (t : ℝ) : R.T (e.exp (t • e.exp.symm g))⁻¹ v = v := by
    rw [← e.neg,← neg_smul,R.fixed_flow _ hv]
  simp only [c,along,ht,Scalar.integral,Scalar.segment,LinearMap.flip_apply]

theorem reverse_row (g : G) {v : V} (hv : s.s (e.exp.symm g) v = 0) :
    R.m α S g v = Scalar.integral e S (α.flip v) g := by
  rw [m,R.fixed_log g hv,R.on_row g hv]

end

include hS hc hP hp in
theorem additive (g k : G) {v : V} (hv : s.s (e.exp.symm k) v = 0) :
    R.m α S (g*k) v = R.m α S g v + S.T g (R.m α S k v) := by
  rw [R.reversed hS hc hP hp,R.fixed_log k hv]

end Parallel

end QINilpotent.PaperI.Mark
