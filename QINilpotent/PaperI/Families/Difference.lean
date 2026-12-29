module

public import QINilpotent.PaperI.Families.Orbit

/-! If the iterated brackets of the perturbation lie in the subgroup, so does the relative product. -/
@[expose] public section
namespace QINilpotent.PaperI.Families
open Module Set
open Filter Topology
open scoped ContDiff Pointwise

variable {I J G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    (C : CentralFiltration e c)
variable {S : Subgroup G} {x y : L}

include C in
theorem difference [FiniteDimensional ℝ L]
    (h : ∀ j < c, (e.ad x ^ j) y ∈ e.directions S) :
    (e.exp x)⁻¹ * e.exp (x+y) ∈ S := by
  have hy : y ∈ core e S x := by
    intro n
    by_cases hn : n < c
    · exact h n hn
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
      change (e.ad x ^ (c+k)) y ∈ e.directions S
      rw [pow_add]
      change (e.ad x ^ c) _ ∈ e.directions S
      rw [C.ad_power_zero]
      exact Submodule.zero_mem _
  let W := Submodule.span ℝ {x} ⊔ core e S x
  have hx : x ∈ W := Submodule.mem_sup_left (Submodule.subset_span (mem_singleton x))
  have hl : core e S x ≤ W := le_sup_right
  have hw : e.closedUnder W := fun _ ha _ hb => hl (core_lower C ha hb)
  have he := C.product_mod hw (M := core e S x) (fun _ ha _ hb => core_lower C ha hb)
    (W.neg_mem hx) (W.add_mem hx (hl hy))
  rw [neg_add_cancel_left] at he
  have hz := (core e S x).add_mem he hy
  rw [sub_add_cancel] at hz
  simpa only [ExpChart.product,e.exp.apply_symm_apply,e.neg] using C.exp_direction (core_le hz)

theorem power_apply [Fintype I] (x y : I → L) (j : ℕ) (i : I) :
    (((chart I C).ad x ^ j) y) i = (e.ad (x i) ^ j) (y i) := by
  induction j with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ j ih =>
    rw [pow_succ',pow_succ']
    change ((chart I C).ad x _ ) i = e.ad (x i) _
    rw [chart_ad]
    exact congrArg (e.ad (x i)) ih

end QINilpotent.PaperI.Families
