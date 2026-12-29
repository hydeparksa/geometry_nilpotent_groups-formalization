module

public import QINilpotent.PaperII.Carnot.Horizontal
public import QINilpotent.Common.ProductError
public import QINilpotent.Common.Congruence
public import Mathlib.GroupTheory.Nilpotent

/-! The leading term of a group commutator is its Lie bracket. We retain the full error estimate in the lower central filtration. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open scoped commutatorElement

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c n : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L]
include H

theorem adjoint_leading (x : L) {y : L} (hy : y ∈ filtration e i n) :
    e.Ad (e.exp x) y - y - e.ad x y ∈ filtration e i (n+2) := by
  let f (t : ℝ) := e.Ad (e.exp (t • x)) y - t • e.ad x y
  have der (t : ℝ) : HasDerivAt f (e.ad x (e.Ad (e.exp (t • x)) y - y)) t := by
    simpa only [map_sub,one_smul] using (ExpChart.Ad_deriv H.smooth x y t).fun_sub
      ((hasDerivAt_id' t).smul_const (e.ad x y))
  have b (t : ℝ) : e.ad x (e.Ad (e.exp (t • x)) y - y) ∈ filtration e i (n+2) := by
    simpa only [zero_add] using
      H.ad_filtration (H.base x) (H.Ad_difference (H.base (t • x)) hy)
  have a := derivative_mem_submodule der b 1
  simpa only [f,one_smul,zero_smul,e.zero,e.Ad_one,sub_zero,sub_right_comm _ (e.ad x y) y] using a

theorem leading (x : L) {y : L} (hy : y ∈ filtration e i n) :
    e.exp.symm ⁅e.exp x,e.exp y⁆ - e.ad x y ∈ filtration e i (n+2) := by
  have b : e.Ad (e.exp x) y - y ∈ H.central.stage (n+1) := by
    simpa only [Stratified.central,zero_add] using H.Ad_difference (H.base x) hy
  have a := H.central.product_error b (show -y - -y ∈ H.central.stage (n+1) by simp)
  have z : e.exp.symm 1 = 0 := e.exp.symm_apply_eq.mpr e.zero.symm
  simp only [ExpChart.product,e.exp_Ad,e.neg,mul_inv_cancel,z,add_neg_cancel,sub_zero,
    ← sub_eq_add_neg] at a
  rw [commutatorElement_def]
  simpa only [sub_add_sub_cancel] using (filtration e i (n+2)).add_mem a (adjoint_leading H x hy)

theorem raises (x : L) {y : L} (hy : y ∈ filtration e i n) :
    e.exp.symm ⁅e.exp x,e.exp y⁆ ∈ filtration e i (n+1) := by
  have b : e.ad x y ∈ filtration e i (n+1) := by
    simpa only [zero_add] using H.ad_filtration (H.base x) hy
  simpa only [sub_add_cancel] using (filtration e i (n+1)).add_mem
    (filtration_antitone (Nat.le_succ _) (leading H x hy)) b

end QINilpotent.PaperII.Audit
