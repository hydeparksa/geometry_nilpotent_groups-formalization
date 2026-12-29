module

public import QINilpotent.Common.Lower

/-! A Lie subalgebra in a nilpotent exponential chart exponentiates to
a closed subgroup. The proof follows the logarithm of exp(x) exp(t y)
and its velocity down the central filtration. -/
@[expose] public section
namespace QINilpotent
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {N : Submodule ℝ L} {c : ℕ}

def ExpChart.ideal (e : ExpChart G L) (N : Submodule ℝ L) : Prop :=
  ∀ x, ∀ ⦃y⦄, y ∈ N → e.ad x y ∈ N

theorem ExpChart.ideal.closedUnder (h : e.ideal N) : e.closedUnder N :=
  fun _ _ _ hy => h _ hy

namespace CentralFiltration
variable [FiniteDimensional ℝ L] (C : CentralFiltration e c)

include C in
theorem product_mem (h : e.closedUnder N) {x y : L} (hx : x ∈ N) (hy : y ∈ N) :
    e.product (x,y) ∈ N := by
  let z := fun t : ℝ => e.product (x,t • y)
  have cd : ContDiff ℝ ∞ z :=
    C.smooth.comp (contDiff_const.prodMk (contDiff_id.smul contDiff_const))
  have der (s : ℝ) : HasDerivAt z (deriv z s) s :=
    (cd.differentiable (by simp) _).hasDerivAt
  have stay (U : Submodule ℝ L) (le : N ≤ U) (hv : ∀ s, deriv z s ∈ U) (t : ℝ) :
      z t ∈ U := by
    have d := derivative_mem_submodule der hv t
    have unit : z 0 = x := by simp [z,ExpChart.product,e.zero]
    rw [unit] at d
    simpa only [sub_add_cancel] using U.add_mem d (le hx)
  have all (k : ℕ) : ∀ s, deriv z s ∈ N ⊔ C.stage k := by
    induction k with
    | zero => simp [C.start]
    | succ k ih =>
      intro s
      have vel : e.dexp (z s) (deriv z s) = y := ExpChart.dexp_product C.smooth x y s
      have diff := C.dexp_mod (C.closed_sup h k)
        (fun _ ha _ hb => C.lower_sup h ha hb) (stay _ le_sup_left ih s) (ih s)
      rw [vel] at diff
      simpa only [sub_sub_cancel] using
        Submodule.sub_mem _ (Submodule.mem_sup_left hy) diff
  have endpt := stay _ le_sup_left (all c) 1
  simpa only [z,one_smul,C.stop,sup_bot_eq] using endpt

noncomputable def subgroup (h : e.closedUnder N) : Subgroup G where
  carrier := {g | e.exp.symm g ∈ N}
  one_mem' := by simp [e.exp.symm_apply_eq.mpr e.zero.symm]
  mul_mem' := by
    intro x y hx hy
    simpa only [ExpChart.product,e.exp.apply_symm_apply] using! C.product_mem h hx hy
  inv_mem' := by
    intro x hx
    have eq : e.exp.symm (x⁻¹) = -e.exp.symm x := by
      apply e.exp.injective
      rw [e.exp.apply_symm_apply,e.neg,e.exp.apply_symm_apply]
    change e.exp.symm (x⁻¹) ∈ N
    rw [eq]
    exact N.neg_mem hx

theorem mem_subgroup (h : e.closedUnder N) (g : G) : g ∈ C.subgroup h ↔ e.exp.symm g ∈ N :=
  Iff.rfl

theorem exp_mem (h : e.closedUnder N) (x : L) : e.exp x ∈ C.subgroup h ↔ x ∈ N := by
  rw [mem_subgroup,e.exp.symm_apply_apply]

theorem closed (h : e.closedUnder N) : IsClosed (C.subgroup h : Set G) :=
  N.isClosed_of_finiteDimensional.preimage e.exp.symm.continuous

theorem normal (h : e.ideal N) : (C.subgroup h.closedUnder).Normal := by
  constructor
  intro x hx g
  have h' := C.Ad_stable (h (e.exp.symm g)) ((C.mem_subgroup h.closedUnder x).mp hx) 1
  rw [one_smul,e.exp.apply_symm_apply] at h'
  have eq := (C.exp_mem h.closedUnder _).mpr h'
  rwa [e.exp_Ad,e.exp.apply_symm_apply] at eq

end CentralFiltration
end QINilpotent
