module

public import QINilpotent.Common.Dexp
public import QINilpotent.Common.Quadratic
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-! A finite descending filtration lowered by brackets. To integrate
a Lie subalgebra, work successively modulo the terms of this filtration. -/
@[expose] public section
namespace QINilpotent
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]

theorem derivative_mem_submodule [FiniteDimensional ℝ L] {f d : ℝ → L} {N : Submodule ℝ L}
    (der : ∀ s, HasDerivAt f (d s) s) (mem : ∀ s, d s ∈ N) (t : ℝ) :
    f t - f 0 ∈ N := by
  have : IsClosed (N : Set L) := N.isClosed_of_finiteDimensional
  have zero (s : ℝ) : HasDerivAt (fun r => N.mkQL (f r)) 0 s := by
    have eq : N.mkQL (d s) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (mem s)
    rw [← eq]
    exact N.mkQL.hasFDerivAt.comp_hasDerivAt _ (der s)
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change N.mkQL (f t - f 0) = 0
  rw [map_sub,primitive_constant zero,smul_zero,add_zero,sub_self]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

structure CentralFiltration (e : ExpChart G L) (c : ℕ) where
  smooth : ContDiff ℝ ∞ e.product
  stage : ℕ → Submodule ℝ L
  start : stage 0 = ⊤
  stop : stage c = ⊥
  nested : Antitone stage
  lower : ∀ x {p : ℕ} {y : L}, y ∈ stage p → e.ad x y ∈ stage (p+1)

namespace ExpChart

def closedUnder (e : ExpChart G L) (N : Submodule ℝ L) : Prop :=
  ∀ ⦃x⦄, x ∈ N → ∀ ⦃y⦄, y ∈ N → e.ad x y ∈ N

end ExpChart

namespace CentralFiltration
variable {e : ExpChart G L} {c : ℕ} (C : CentralFiltration e c) {N : Submodule ℝ L}

theorem lower_sup (h : e.closedUnder N) {p : ℕ} {x y : L} (hx : x ∈ N ⊔ C.stage p)
    (hy : y ∈ N ⊔ C.stage p) : e.ad x y ∈ N ⊔ C.stage (p+1) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add e.ad,add_apply,map_add (e.ad a),ExpChart.ad_skew C.smooth b]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left (h ha hu))
    (Submodule.mem_sup_right (C.lower a hv))) (Submodule.neg_mem _
      (Submodule.mem_sup_right (C.lower _ hb)))

theorem closed_sup (h : e.closedUnder N) (p : ℕ) : e.closedUnder (N ⊔ C.stage p) :=
  fun _ hx _ hy => (sup_le_sup_left (C.nested (Nat.le_succ p)) N) (C.lower_sup h hx hy)

variable [FiniteDimensional ℝ L]

include C in
theorem Ad_stable {x y : L} (h : ∀ a ∈ N, e.ad x a ∈ N) (hy : y ∈ N) (t : ℝ) :
    e.Ad (e.exp (t • x)) y ∈ N := by
  suffices all : ∀ k t, e.Ad (e.exp ((t : ℝ) • x)) y ∈ N ⊔ C.stage k by
    simpa only [C.stop,sup_bot_eq] using all c t
  intro k
  induction k with
  | zero => simp [C.start]
  | succ k ih =>
    intro r
    have d := derivative_mem_submodule (ExpChart.Ad_deriv C.smooth x y)
      (N := N ⊔ C.stage (k+1)) (fun s => by
        obtain ⟨a,ha,b,hb,eq⟩ := Submodule.mem_sup.mp (ih s)
        rw [← eq,map_add]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (h _ ha))
          (Submodule.mem_sup_right (C.lower x hb))) r
    rw [zero_smul,e.zero,e.Ad_one] at d
    simpa only [sub_add_cancel] using Submodule.add_mem _ d (Submodule.mem_sup_left hy)

include C in
theorem Ad_mem (h : e.closedUnder N) {x y : L} (hx : x ∈ N) (hy : y ∈ N) (t : ℝ) :
    e.Ad (e.exp (t • x)) y ∈ N := C.Ad_stable (fun _ ha => h hx ha) hy t

include C in
theorem Ad_mod (h : e.closedUnder N) {M : Submodule ℝ L}
    (hh : ∀ ⦃x⦄, x ∈ N → ∀ ⦃y⦄, y ∈ N → e.ad x y ∈ M)
    {x y : L} (hx : x ∈ N) (hy : y ∈ N) (t : ℝ) : e.Ad (e.exp (t • x)) y - y ∈ M := by
  have d := derivative_mem_submodule (ExpChart.Ad_deriv C.smooth x y)
    (fun s => hh hx (C.Ad_mem h hx hy s)) t
  rwa [zero_smul,e.zero,e.Ad_one] at d

include C in
theorem dexp_mod (h : e.closedUnder N) {M : Submodule ℝ L}
    (hh : ∀ ⦃x⦄, x ∈ N → ∀ ⦃y⦄, y ∈ N → e.ad x y ∈ M)
    {x y : L} (hx : x ∈ N) (hy : y ∈ N) : e.dexp x y - y ∈ M := by
  have der (t : ℝ) : HasDerivAt (fun s : ℝ => e.dexp (s • x) (s • y) - s • y)
      (e.Ad (e.exp (t • (-x))) y - y) t := by
    simpa only [one_smul] using (ExpChart.dexp_variation C.smooth x y t).fun_sub
      ((hasDerivAt_id' t).smul_const y)
  have d := derivative_mem_submodule der (C.Ad_mod h hh (N.neg_mem hx) hy) 1
  simpa only [one_smul,zero_smul,map_zero,sub_zero] using d

end CentralFiltration
end QINilpotent
