module

public import QINilpotent.PaperI.InnerAction.Motion

/-! Parallel transport on the row space, with scalar-tested infinitesimal action. -/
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

structure Parallel (e : ExpChart G L) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Rows e V) where
  T : G →* Module.End ℝ V
  continuous : ∀ (v : V) (x : Dual ℝ V), Continuous (fun g => x (T g v))
  der : ∀ (a : L) (v : V) (x : Dual ℝ V),
    HasDerivAt (fun t : ℝ => x (T (e.exp (t • a)) v)) (x (s.s a v)) 0

namespace Outer
variable (P : Outer e l A N U)

noncomputable def dual : G →* Module.End ℝ (Dual ℝ U) where
  toFun g := (P.action C D g⁻¹).dualMap
  map_mul' g k := by
    rw [mul_inv_rev,map_mul]
    rfl
  map_one' := by rw [inv_one,map_one]; rfl

theorem dual_exp (a : L) (v : U) (f : Dual ℝ U) :
    P.dual C D (e.exp a) f v = f (P.p (l.Ad (l.exp (-A a)) (P.s v))) := by
  change f (P.motion (e.exp a)⁻¹ v) = _
  rw [← e.neg,P.motion_exp,map_neg]

theorem dual_deriv (a : L) (v : U) (f : Dual ℝ U) :
    HasDerivAt (fun t : ℝ => P.dual C D (e.exp (t • a)) f v)
      (-f (P.p (l.ad (A a) (P.s v)))) 0 := by
  have hh := (f.comp P.p).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (ExpChart.Ad_deriv D.smooth (-A a) (P.s v) 0)
  simp only [zero_smul,l.zero,l.Ad_one,map_neg,neg_apply,
    LinearMap.coe_toContinuousLinearMap',LinearMap.comp_apply,Function.comp_def] at hh
  simp_rw [P.dual_exp C D,map_smul,← smul_neg]
  exact hh

noncomputable def parallel [FiniteDimensional ℝ U] (R : Coeff e U)
    (he : ∀ a v, R.r a v = P.p (l.ad (A a) (P.s v))) : Parallel e R.rows where
  T := P.dual C D
  continuous f x := by
    obtain ⟨v,rfl⟩ := (Module.evalEquiv ℝ U).surjective x
    exact (P.continuous_motion f v).comp continuous_inv
  der a f x := by
    obtain ⟨v,rfl⟩ := (Module.evalEquiv ℝ U).surjective x
    change HasDerivAt (fun t : ℝ => P.dual C D (e.exp (t • a)) f v) (-f (R.r a v)) 0
    rw [he]
    exact P.dual_deriv C D a v f

end Outer

end QINilpotent.PaperI.Mark
