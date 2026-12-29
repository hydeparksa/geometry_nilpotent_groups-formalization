module

public import QINilpotent.PaperII.ShortExterior.Expansion

/-! The order on basis tuples is the sum of their root heights. Thus replacing a double root by a simple root makes the tuple smaller. -/
@[expose] public section
namespace QINilpotent.PaperII.Short.Exterior
open Module Koszul
open scoped RealInnerProductSpace
variable {U W I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [AddCommGroup W] [Module ℝ W] [Fintype I] {n k : ℕ}
    {X R : U →ₗ[ℝ] Module.End ℝ W} {b : OrthonormalBasis I ℝ U}
    {C : U →ₗ[ℝ] Module.End ℝ U} {A B : Module.End ℝ U}


open Function

def loss (r : I → ℕ) (u : Fin k → I) := ∑ j, r (u j)

omit [Fintype I] in
theorem loss_lt (r : I → ℕ) (u : Fin k → I) (j : Fin k) (i : I) (h : r i < r (u j)) :
    loss r (update u j i) < loss r u := by
  apply Finset.sum_lt_sum
  · intro l _
    by_cases c : l = j
    · simpa only [c,update_self] using h.le
    rw [update_of_ne c]
  exact ⟨j,Finset.mem_univ _,by rwa [update_self]⟩

theorem update_basis (b : OrthonormalBasis I ℝ U) (u : Fin k → I) (j : Fin k) (i : I) :
    update (b ∘ u) j (b i) = b ∘ update u j i := by
  funext l
  by_cases c : l = j
  · simp [c]
  simp [update_of_ne c]

theorem smaller (b : OrthonormalBasis I ℝ U) (r : I → ℕ) (f : Alt U W k)
    (step : ∀ u : Fin k → I, (∀ j i, r i < r (u j) → f (update (b ∘ u) j (b i)) = 0) →
      f (b ∘ u) = 0) : f = 0 := by
  apply AlternatingMap.coe_multilinearMap_injective
  apply Basis.ext_multilinear (fun _ => b.toBasis)
  intro u
  change f (b ∘ u) = 0
  induction u using (measure (loss r)).wf.induction with
  | h u ih =>
    apply step
    intro j i hi
    rw [update_basis]
    exact ih _ (loss_lt r u j i hi)

end QINilpotent.PaperII.Short.Exterior
