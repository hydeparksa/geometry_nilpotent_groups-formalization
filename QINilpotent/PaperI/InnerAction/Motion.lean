module

public import QINilpotent.PaperI.InnerAction.Adjoint

/-! Integrate the outer action, using the logarithmic product modulo the inner ideal. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff

variable {G L K H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {l : ExpChart K H}
    {N : Submodule ℝ H}
    {A : L →ₗ[ℝ] H} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {c d : ℕ} (C : CentralFiltration e c) (D : CentralFiltration l d)
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ H]

namespace Outer
variable (P : Outer e l A N U)

noncomputable def motion (g : G) : Module.End ℝ U :=
  (P.p.comp (l.Ad (l.exp (A (e.exp.symm g)))).toLinearMap).comp P.s

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ H] in
theorem motion_exp (x : L) (v : U) :
    P.motion (e.exp x) v = P.p (l.Ad (l.exp (A x)) (P.s v)) := by
  simp only [motion,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,e.exp.symm_apply_apply]

include D in
omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ H] in
theorem motion_proj (x : L) {y : H} (hy : y ∈ N) :
    P.motion (e.exp x) (P.p y) = P.p (l.Ad (l.exp (A x)) y) := by
  rw [P.motion_exp]
  exact P.adj_congr D (by rw [sub_self]; exact N.zero_mem) (P.mem _) hy (P.inv _)

include C D in
theorem motion_mul (g k : G) (v : U) :
    P.motion (g*k) v = P.motion g (P.motion k v) := by
  obtain ⟨x,rfl⟩ := e.exp.surjective g
  obtain ⟨y,rfl⟩ := e.exp.surjective k
  have hh := D.Ad_stable (P.ideal (A y)) (P.mem v) 1
  rw [one_smul] at hh
  rw [P.motion_exp y,P.motion_proj D x hh,← l.Ad_mul]
  have he := P.adj_congr D (log_mul C D P.ideal P.curv x y) (P.mem v) (P.mem v) rfl
  rw [ExpChart.product,l.exp.apply_symm_apply] at he
  exact he.symm

noncomputable def action : G →* Module.End ℝ U where
  toFun := P.motion
  map_mul' g k := LinearMap.ext (P.motion_mul C D g k)
  map_one' := by
    refine LinearMap.ext fun v => ?_
    rw [← e.zero,P.motion_exp,map_zero,l.zero,l.Ad_one,P.inv]
    rfl

theorem continuous_motion (f : Dual ℝ U) (v : U) :
    Continuous (fun g => f (P.motion g v)) := by
  have hh : Continuous (fun g => l.Ad (l.exp (A (e.exp.symm g))) (P.s v)) := by
    rw [l.exp.isEmbedding.continuous_iff]
    simp only [Function.comp_def,l.exp_Ad]
    have hc := l.exp.continuous.comp (A.continuous_of_finiteDimensional.comp e.exp.symm.continuous)
    exact (hc.mul continuous_const).mul hc.inv
  exact (f.comp P.p).continuous_of_finiteDimensional.comp hh

end Outer

end QINilpotent.PaperI.Mark
