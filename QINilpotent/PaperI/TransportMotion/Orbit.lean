module

public import QINilpotent.PaperI.TransportMotion.Speed

/-! The primal action from row transport. Its orbit preserves every stable subspace and every infinitesimally invariant triple. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

variable {G L U : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [AddCommGroup U] [Module ℝ U] {r : Coeff e U} (R : Parallel e r.rows)
variable [FiniteDimensional ℝ U]

noncomputable def motion (g : G) : Module.End ℝ U :=
  (evalEquiv ℝ U).symm.toLinearMap.comp ((R.T g⁻¹).dualMap.comp (Dual.eval ℝ U))

theorem motion_eval (g : G) (l : Dual ℝ U) (x : U) : l (motion R g x) = R.T g⁻¹ l x := by
  have h := (evalEquiv ℝ U).apply_symm_apply ((R.T g⁻¹).dualMap (Dual.eval ℝ U x))
  exact congrArg (fun m => m l) h

theorem motion_row (g : G) (l : Dual ℝ U) : l.comp (motion R g) = R.T g⁻¹ l :=
  LinearMap.ext (motion_eval R g l)

theorem motion_one (x : U) : motion R 1 x = x := by
  apply (evalEquiv ℝ U).injective
  apply LinearMap.ext
  intro l
  change l _ = l _
  rw [motion_eval,inv_one,map_one,one_apply_eq_self]

theorem motion_speed (X : L) (x : U) (t : ℝ) :
    Speed (fun s : ℝ => motion R (e.exp (s • X)) x)
      (r.r X (motion R (e.exp (t • X)) x)) t := by
  intro l
  have h := R.der (-X) l ((Dual.eval ℝ U x).comp (R.T (e.exp (t • X))⁻¹))
  have a : r.rows.s (-X) l = l.comp (r.r X) := by
    rw [map_neg,LinearMap.neg_apply,r.row,neg_neg]
  rw [a,hasDerivAt_iff_tendsto_slope_zero] at h
  change HasDerivAt _ ((l.comp (r.r X)) (motion R (e.exp (t • X)) x)) t
  rw [motion_eval,hasDerivAt_iff_tendsto_slope_zero]
  have line (s : ℝ) : e.exp ((t+s) • X) = e.exp (s • X) * e.exp (t • X) := by
    rw [add_comm,e.line]
  simpa only [smul_neg,e.neg,inv_one,zero_add,zero_smul,e.zero,map_one,one_apply_eq_self,
    line,mul_inv_rev,map_mul,mul_apply_eq_comp,motion_eval] using! h

theorem motion_mem {A : Submodule ℝ U} (stable : Stable r.r A) {x : U} (hx : x ∈ A)
    (X : L) (t : ℝ) : motion R (e.exp (t • X)) x ∈ A := by
  obtain ⟨k,hk⟩ := r.nil X
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff A _).mp
  intro l hl
  have he := tested_series (A := r.r X) (f := fun s : ℝ => motion R (e.exp (s • X)) x)
    (motion_speed R X x) (k := k) (fun _ => by rw [hk]; rfl) t l
  rw [he,zero_smul,e.zero,motion_one]
  refine Finset.sum_eq_zero fun j hj => ?_
  clear hj
  have hmem : (r.r X ^ j) x ∈ A := by
    induction j with
    | zero => rw [pow_zero]; exact hx
    | succ j ih => rw [pow_succ']; exact stable _ _ ih
  rw [(A.mem_dualAnnihilator _).mp hl _ hmem,smul_zero]

open Detection

theorem motion_invariant {T : Triple U ℝ} (h : Compatible T r.r)
    (X : L) (x y z : U) (t : ℝ) :
    T.T (motion R (e.exp (t • X)) x) (motion R (e.exp (t • X)) y)
        (motion R (e.exp (t • X)) z) = T.T x y z := by
  let f (s : ℝ) := motion R (e.exp (s • X))
  have hd (s : ℝ) : HasDerivAt (fun a => T.T (f a x) (f a y) (f a z)) 0 s := by
    have d := ((motion_speed R X x s).pair (motion_speed R X y s) T.T).bilinear
      (motion_speed R X z s) (Dual.eval ℝ U).flip
    change HasDerivAt _ ((T.T (r.r X (f s x)) (f s y) (f s z) +
      T.T (f s x) (r.r X (f s y)) (f s z)) + T.T (f s x) (f s y) (r.r X (f s z))) s at d
    rwa [h.invariant] at d
  simpa only [f,smul_zero,add_zero,zero_add,zero_smul,e.zero,motion_one] using primitive_constant hd t

end QINilpotent.PaperI.Transport
