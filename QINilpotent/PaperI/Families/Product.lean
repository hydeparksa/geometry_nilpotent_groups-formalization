module

public import QINilpotent.PaperI.Families.Restriction

/-! Finite-dimensional Lie algebras of families are closed under pointwise BCH products. -/
@[expose] public section
namespace QINilpotent.PaperI.Families
open Module Set
open Filter Topology
open scoped ContDiff Pointwise

variable {I J G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    (C : CentralFiltration e c)
variable {U V : Submodule ℝ (I → L)}
variable [FiniteDimensional ℝ L]
variable (h : U.FG) (b : ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ U → bracket e x y ∈ U)

include C b h

theorem product_mem {x y : I → L} (hx : x ∈ U) (hy : y ∈ U) :
    (fun i => e.product (x i,y i)) ∈ U := by
  apply recognised h
  intro t
  let f := LinearMap.funLeft ℝ L (Subtype.val : t → I)
  have stab : (chart t C).closedUnder (U.map f) := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨u,hu,rfl⟩
    rw [chart_ad]
    exact ⟨_,b ha hu,rfl⟩
  have hh := (filtration t C).product_mem stab (U.mem_map_of_mem hx) (U.mem_map_of_mem hy)
  obtain ⟨z,hz,hf⟩ := hh
  exact ⟨_,hz,fun i hi => congrFun hf ⟨i,hi⟩⟩

def group (C : CentralFiltration e c) (h : U.FG)
    (b : ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ U → bracket e x y ∈ U) : Subgroup (I → G) where
  carrier := {g | (fun i => e.exp.symm (g i)) ∈ U}
  one_mem' := by
    have eq : e.exp.symm 1 = 0 := e.exp.symm_apply_eq.mpr e.zero.symm
    simpa only [Set.mem_ofPred_eq,Pi.one_apply,eq] using! U.zero_mem
  mul_mem' := by
    intro g k hg hk
    have hh := product_mem C h b (x := fun i => e.exp.symm (g i))
      (y := fun i => e.exp.symm (k i)) hg hk
    simpa only [Set.mem_ofPred_eq,Pi.mul_apply,ExpChart.product,e.exp.apply_symm_apply] using hh
  inv_mem' := by
    intro g hg
    have eq (a : G) : e.exp.symm a⁻¹ = -(e.exp.symm a) := by
      apply e.exp.injective; simp [e.neg]
    change (fun i => e.exp.symm ((g i)⁻¹)) ∈ U
    simp_rw [eq]
    exact U.neg_mem (show (fun i => e.exp.symm (g i)) ∈ U from hg)

theorem mem_group (x : I → L) : (fun i => e.exp (x i)) ∈ group C h b ↔ x ∈ U := by
  change (fun i => e.exp.symm (e.exp (x i))) ∈ U ↔ _
  simp

end QINilpotent.PaperI.Families
