module

public import QINilpotent.PaperII.ShortExterior.Triangle

/-! On invariants the compact part is a negative sum of squares. Pairing pointwise avoids a choice of inner product on exterior powers. -/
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

theorem rows (h : Triangle b C X R r E K M) (g : Bright b E K M f)
    (u : Fin k → I) (p : ∀ j i, r i < r (u j) → f (update (b ∘ u) j (b i)) = 0) :
    ∑ j, ∑ i, block b C X R (b (u j)) (b i) (f (update (b ∘ u) j (b i))) =
      ∑ j, E (u j) (f (b ∘ u)) - ∑ l, M l (M l (f (b ∘ u))) := by
  simp_rw [row h u p]
  rw [Finset.sum_sub_distrib,Finset.sum_comm (s := (Finset.univ : Finset (Fin k)))
    (t := Finset.univ)]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [← map_sum,g.fixed l (b ∘ u)]
  rfl

theorem positive_rows (h : Triangle b C X R r E K M) {f : Alt U W (k+1)}
    (g : Bright b E K M f) (u : Fin (k+1) → I) (nz : f (b ∘ u) ≠ 0) :
    0 < ⟪positive b X R (f (b ∘ u)) + (∑ j, E (u j) (f (b ∘ u)) -
      ∑ l, M l (M l (f (b ∘ u)))),f (b ∘ u)⟫ := by
  rw [inner_add_left,inner_sub_left,pairing h.adj,sum_inner,sum_inner]
  refine add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => real_inner_self_nonneg)
    (sub_pos.mpr (lt_of_le_of_lt ?_ (Finset.sum_pos (fun _ _ => g.growth _ _ nz)
      Finset.univ_nonempty)))
  apply Finset.sum_nonpos
  intro l _
  rw [h.skew]
  exact neg_nonpos.mpr real_inner_self_nonneg

theorem closed (h : Triangle b C X R r E K M) {f : Alt U W (k+1)}
    (g : Bright b E K M f)
    (z : d R C (k+1) f = 0) (t : d R C k (down b X k f) = 0) : f = 0 := by
  apply smaller b r
  intro u p
  by_contra nz
  have a := (expand h.comp b X f (b ∘ u)).symm
  simp only [Function.comp_apply] at a
  rw [rows h g u p,z,t,map_zero,zero_apply,zero_add] at a
  have pos := positive_rows h g u nz
  rw [a,inner_zero_left] at pos
  exact lt_irrefl _ pos

end QINilpotent.PaperII.Short.Exterior
