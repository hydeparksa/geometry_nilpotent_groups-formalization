module

public import QINilpotent.Common.FiniteSeries

/-! The operator ψ(ad x) in exponential coordinates. Geometrically it
is the derivative at zero of left translation by exp x. Algebraically
it is the finite geometric series in the defect of dexp from 1. -/
@[expose] public section
namespace QINilpotent
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {c : ℕ} (C : CentralFiltration e c)

namespace ExpChart

noncomputable def psi (e : ExpChart G L) (x : L) :=
  fderiv ℝ (fun y => e.product (x,y)) 0

variable (law : ContDiff ℝ ∞ e.product)

omit [IsTopologicalGroup G] in
include law in
theorem smooth_psi : ContDiff ℝ ∞ e.psi :=
  ContDiff.fderiv (f := fun x y => e.product (x,y)) law contDiff_const (by simp)

omit [IsTopologicalGroup G] in
include law in
theorem left_at_zero (x : L) :
    HasFDerivAt (fun y => e.product (x,y)) (e.psi x) 0 :=
  ((law.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _).hasFDerivAt

omit [IsTopologicalGroup G] in
include law in
theorem dexp_psi (x y : L) : e.dexp x (e.psi x y) = y := by
  let f (z : L) := e.product (x,z)
  have sm : ContDiff ℝ ∞ (e.relative x) :=
    (smooth_relative law).comp (contDiff_const.prodMk contDiff_id)
  have eq : e.relative x ∘ f = id := by
    funext z
    simp [relative,f,product]
  have zero : f 0 = x := by simp [f,product,e.zero]
  have d := ((sm.differentiable (by simp) (f 0)).hasFDerivAt.comp 0
    (show HasFDerivAt f (e.psi x) 0 from left_at_zero law x))
  rw [zero,eq] at d
  exact congrArg (fun T : L →L[ℝ] L => T y) (d.unique (hasFDerivAt_id _))

omit [IsTopologicalGroup G] in
include law in
theorem psi_dexp (x y : L) : e.psi x (e.dexp x y) = y := by
  have sm : ContDiff ℝ ∞ (e.relative x) :=
    (smooth_relative law).comp (contDiff_const.prodMk contDiff_id)
  have eq : (fun z => e.product (x,z)) ∘ e.relative x = id := by
    funext z
    simp [product,e.exp_relative]
  have l : HasFDerivAt (fun z => e.product (x,z)) (e.psi x) (e.relative x x) := by
    rw [e.relative_self]
    exact left_at_zero law x
  have d := l.comp x (sm.differentiable (by simp) x).hasFDerivAt
  rw [eq] at d
  exact congrArg (fun T : L →L[ℝ] L => T y) (d.unique (hasFDerivAt_id _))

include law in
theorem dexp_ad (x y : L) : e.dexp x (e.ad x y) + e.Ad (e.exp (-x)) y = y := by
  have eq (s : ℝ) : e.Ad (e.exp (s • (-x))) x = x := by
    simpa only [smul_neg,neg_smul] using e.Ad_line x (-s)
  have h (s : ℝ) : HasDerivAt (fun t : ℝ =>
      e.dexp (t • x) (t • e.ad x y) + e.Ad (e.exp (t • (-x))) y) 0 s := by
    have d := (dexp_variation law x (e.ad x y) s).fun_add (Ad_deriv law (-x) y s)
    rw [Ad_ad law,eq,map_neg,show ∀ z, (-e.ad x) z = -(e.ad x z) from fun _ => rfl,
      add_neg_cancel] at d
    exact d
  simpa only [zero_smul,one_smul,map_zero,e.zero,e.Ad_one,zero_add,smul_zero,add_zero] using
    primitive_constant h 1

end ExpChart

namespace CentralFiltration

include C in
theorem defect_lower (x : L) {p : ℕ} {y : L} (hy : y ∈ C.stage p) :
    (1 - e.dexp x : L →L[ℝ] L) y ∈ C.stage (p+1) := by
  change y - e.dexp x y ∈ _
  rw [C.dexp_series]
  cases c with
  | zero =>
    have zero := C.ad_power_zero x y
    rw [show y = 0 from zero]
    simp
  | succ c =>
    rw [Finset.sum_range_succ']
    have h : ∀ j : ℕ, ((e.ad (-x))^j) y ∈ C.stage p := by
      intro j
      induction j with
      | zero => exact hy
      | succ j ih =>
        rw [pow_succ']
        exact C.nested (Nat.le_succ p) (C.lower (-x) ih)
    rw [zero_add,Nat.factorial_one,Nat.cast_one,inv_one,one_smul,pow_zero]
    change y - (_ + y) ∈ _
    rw [add_comm _ y,← sub_sub,sub_self,zero_sub]
    apply Submodule.neg_mem
    apply Submodule.sum_mem
    intro j _
    rw [pow_succ']
    exact Submodule.smul_mem _ _ (C.lower (-x) (h j))

include C in
theorem psi_series (x y : L) :
    e.psi x y = ∑ j ∈ Finset.range c, ((1-e.dexp x : L →L[ℝ] L)^j) y := by
  let A := (1-e.dexp x : L →L[ℝ] L)
  have stop : (A^c) y = 0 := by
    have d (k : ℕ) : (A^k) y ∈ C.stage k := by
      induction k with
      | zero => rw [C.start]; exact Submodule.mem_top
      | succ k ih => rw [pow_succ']; exact C.defect_lower x ih
    simpa only [C.stop,Submodule.mem_bot] using d c
  have eq (j : ℕ) : e.dexp x ((A^j) y) = (A^j) y - (A^(j+1)) y := by
    rw [pow_succ']
    change e.dexp x _ = (A^j) y - ((A^j) y - e.dexp x ((A^j) y))
    rw [sub_sub_cancel]
  have h := Finset.sum_range_sub' (fun j => (A^j) y) c
  rw [stop,sub_zero,pow_zero] at h
  have inv : e.dexp x (∑ j ∈ Finset.range c, (A^j) y) = y := by
    rw [map_sum]
    simp_rw [eq]
    exact h
  exact (congrArg (e.psi x) inv).symm.trans (ExpChart.psi_dexp C.smooth x _)

end CentralFiltration
end QINilpotent
