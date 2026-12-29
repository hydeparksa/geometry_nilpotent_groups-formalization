module

public import QINilpotent.PaperI.Families.Difference

/-! Uniform control of a change of endpoint by balancing the lengths of its letters. -/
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
variable {S : Subgroup (I → G)} {x y : I → L}

include C

theorem perturb (h : ∀ j < c, Lines e S (fun i => (e.ad (x i) ^ j) (y i))) :
    (fun i => (e.exp (x i))⁻¹ * e.exp (x i + y i)) ∈ S := by
  let v (j : ℕ) (i : I) := (e.ad (x i) ^ j) (y i)
  refine transfer C (s := v '' Set.Iio c) ((Set.finite_Iio c).image _)
    (by rintro _ ⟨j,hj,rfl⟩; exact h j hj) ?_
  intro t T ht
  apply difference (filtration t C) (x := fun i : t => x i.val) (y := fun i : t => y i.val)
  intro j hj
  have he := ht (v j) ⟨j,hj,rfl⟩
  have eq : ((chart t C).ad (fun i : t => x i.val) ^ j) (fun i : t => y i.val) =
      fun i : t => v j i.val := funext (power_apply _ _ _ _)
  rwa [eq]

theorem Lines.iterate (hx : Lines e S x) (hy : Lines e S y) (j : ℕ) :
    Lines e S (fun i => (e.ad (x i) ^ j) (y i)) := by
  induction j with
  | zero => simp only [pow_zero]; exact hy
  | succ j ih => simp only [pow_succ']; exact hx.ad C ih

omit C [FiniteDimensional ℝ L] in
theorem cancel_scale (x y : L) {r : ℝ} (hr : r ≠ 0) (j : ℕ) :
    (e.ad (r⁻¹ • x) ^ j) (r^j • y) = (e.ad x ^ j) y := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',pow_succ',pow_succ',mul_smul,map_smul e.ad]
    change r⁻¹ • e.ad x (((r⁻¹ • e.ad x) ^ j) (r • (r^j • y))) = e.ad x _
    rw [map_smul,map_smul,inv_smul_smul₀ hr]
    exact congrArg (e.ad x) (by simpa only [map_smul e.ad] using! ih)

theorem balance (r : I → ℝ) (hr : ∀ i, r i ≠ 0)
    (hx : Lines e S (fun i => (r i)⁻¹ • x i))
    (hy : ∀ j < c, Lines e S (fun i => r i ^ j • y i)) :
    (fun i => (e.exp (x i))⁻¹ * e.exp (x i + y i)) ∈ S := by
  apply perturb C
  intro j hj
  simpa only [cancel_scale _ _ (hr _) j] using hx.iterate C (hy j hj) j

end QINilpotent.PaperI.Families
