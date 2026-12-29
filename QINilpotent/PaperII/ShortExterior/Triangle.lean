module

public import QINilpotent.PaperII.ShortExterior.Order

/-! The diagonal block has a torus contribution and a compact contribution. The other potentially non-zero entries lower the order of the argument of the cochain. -/
@[expose] public section
namespace QINilpotent.PaperII.Short.Exterior
open Module Koszul
open scoped RealInnerProductSpace
variable {U W I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Fintype I] {n k : ℕ}
    {X R : U →ₗ[ℝ] Module.End ℝ W} {b : OrthonormalBasis I ℝ U}
    {C : U →ₗ[ℝ] Module.End ℝ U} {A B : Module.End ℝ U}

variable {J : Type*} [Fintype J] {K : J → Module.End ℝ U} {M : J → Module.End ℝ W}
    {E : I → Module.End ℝ W} {f : Alt U W k} {r : I → ℕ}


open Function

structure Triangle (b : OrthonormalBasis I ℝ U) (C : U →ₗ[ℝ] Module.End ℝ U)
    (X R : U →ₗ[ℝ] Module.End ℝ W) (r : I → ℕ) (E : I → Module.End ℝ W)
    (K : J → Module.End ℝ U) (M : J → Module.End ℝ W) : Prop where
  comp : Compatible R C
  adj : Adjoints X R
  skew : ∀ l x y, ⟪M l x,y⟫ = -⟪x,M l y⟫
  entries : ∀ a i, r a ≤ r i → ∀ z, block b C X R (b a) (b i) z =
    ⟪b i,b a⟫ • E a z - ∑ l, ⟪b i,K l (b a)⟫ • M l z

structure Bright (b : OrthonormalBasis I ℝ U) (E : I → Module.End ℝ W)
    (K : J → Module.End ℝ U) (M : J → Module.End ℝ W) (f : Alt U W k) : Prop where
  growth : ∀ a (u : Fin k → I), f (b ∘ u) ≠ 0 → 0 < ⟪E a (f (b ∘ u)),f (b ∘ u)⟫
  fixed : ∀ l (v : Fin k → U), M l (f v) = ∑ j, f (update v j (K l (v j)))

theorem row (h : Triangle b C X R r E K M) (u : Fin k → I)
    (p : ∀ j i, r i < r (u j) → f (update (b ∘ u) j (b i)) = 0) (j : Fin k) :
    ∑ i, block b C X R (b (u j)) (b i) (f (update (b ∘ u) j (b i))) =
      E (u j) (f (b ∘ u)) - ∑ l, M l (f (update (b ∘ u) j (K l (b (u j))))) := by
  let v := b ∘ u
  have t (i : I) : block b C X R (b (u j)) (b i) (f (update v j (b i))) =
      ⟪b i,v j⟫ • E (u j) (f (update v j (b i))) -
        ∑ l, ⟪b i,K l (v j)⟫ • M l (f (update v j (b i))) := by
    rcases le_or_gt (r (u j)) (r i) with e|e
    · exact h.entries _ _ e _
    rw [show f (update v j (b i)) = 0 from p j i e]
    simp [block]
  change ∑ i, block b C X R (b (u j)) (b i) (f (update v j (b i))) = _
  simp_rw [t,← map_smul]
  rw [Finset.sum_sub_distrib,Finset.sum_comm (s := (Finset.univ : Finset I)) (t := Finset.univ)]
  simp_rw [← map_sum,contract,update_eq_self]
  rfl

end QINilpotent.PaperII.Short.Exterior
