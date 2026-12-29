module

public import QINilpotent.PaperI.TransportMetric.Frame

/-! The ambient action on the regular quotient. Each passive diagonal entry is an eigenrow for the nilpotent action on the passive space, so the action is skew in the definite metric. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
variable {L : Type*} {ρ : L → Module.End ℝ U}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Frame T ι)
    (h : Compatible T ρ)

namespace Frame

theorem entry {s : U} (hs : s ∈ T.first) (j : ι) (x : U) :
    T.T (F.e j) x s = F.x j x * T.T (F.e j) (F.e j) s := by
  have b := passive_right hs (F.span x) (F.e j)
  simp only [map_sub,LinearMap.sub_apply,sub_eq_zero,_root_.map_sum,LinearMap.sum_apply,
    map_smul,LinearMap.smul_apply,smul_eq_mul] at b
  rw [b,Finset.sum_eq_single j]
  · intro l _ ne
    rw [F.diagonal s hs j l ne.symm,mul_zero]
  · simp

include F in
theorem zero_form {s : U} (hs : s ∈ T.first)
    (hz : ∀ j, T.T (F.e j) (F.e j) s = 0) (x y : U) : T.T x y s = 0 := by
  have b := passive_left hs (F.span x) y
  simp only [map_sub,LinearMap.sub_apply,sub_eq_zero,_root_.map_sum,LinearMap.sum_apply,
    map_smul,LinearMap.smul_apply,smul_eq_mul] at b
  rw [b]
  apply Finset.sum_eq_zero
  intro i _
  rw [F.entry hs,hz,mul_zero,mul_zero]

include h

theorem eigen (a : L) (j : ι) {s : U} (hs : s ∈ T.first) :
    T.T (F.e j) (F.e j) (ρ a s) =
      (-2 * F.x j (ρ a (F.e j))) * T.T (F.e j) (F.e j) s := by
  have z := h.invariant a (F.e j) (F.e j) s
  rw [passive_symm hs (ρ a (F.e j)),F.entry hs] at z
  linarith

theorem skew (a : L) (x y : U) : T.T (ρ a x) y F.d + T.T x (ρ a y) F.d = 0 := by
  obtain ⟨k,hk⟩ := h.single a
  have zero (j : ι) : -2 * F.x j (ρ a (F.e j)) = 0 := by
    let r := -2 * F.x j (ρ a (F.e j))
    have step (n : ℕ) : (ρ a ^ n) F.d ∈ T.first ∧
        T.T (F.e j) (F.e j) ((ρ a ^ n) F.d) = r^n := by
      induction n with
      | zero => simp [F.passive,F.unit]
      | succ n ih =>
        rw [pow_succ',mul_apply_eq_comp,F.eigen h a j ih.1,ih.2,pow_succ' r]
        exact ⟨h.first a _ ih.1,rfl⟩
    by_contra hn
    apply pow_ne_zero k hn
    have b := (step k).2
    rw [hk,LinearMap.zero_apply,map_zero] at b
    exact b.symm
  have diag (j : ι) : T.T (F.e j) (F.e j) (ρ a F.d) = 0 := by
    rw [F.eigen h a j F.passive,zero,zero_mul]
  have z := h.invariant a x y F.d
  rwa [F.zero_form (h.first a _ F.passive) diag,add_zero] at z

theorem regular_action (hd : Definite T F.d) (a : L) (x : U) : ρ a x ∈ radical T := by
  have lower (y : U) (hy : ρ a (ρ a y) ∈ radical T) : ρ a y ∈ radical T := by
    apply (hd.vanish _).mp
    have z := F.skew h a y (ρ a y)
    rwa [passive_right F.passive hy,add_zero] at z
  obtain ⟨k,hk⟩ := h.single a
  have vanish (n : ℕ) (hn : (ρ a ^ n) (ρ a x) ∈ radical T) : ρ a x ∈ radical T := by
    induction n with
    | zero => exact hn
    | succ n ih =>
      apply ih
      rw [pow_succ',mul_apply_eq_comp] at hn
      cases n with
      | zero => exact lower x hn
      | succ n =>
        rw [pow_succ',mul_apply_eq_comp] at hn ⊢
        exact lower _ hn
  exact vanish k (by rw [hk,LinearMap.zero_apply]; exact Submodule.zero_mem _)

end Frame

end QINilpotent.PaperI.Transport
