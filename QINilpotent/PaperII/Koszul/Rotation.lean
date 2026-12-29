module

public import QINilpotent.PaperII.Koszul.Expansion

/-! A rotation in the inserted slot contributes twice the complementary dimension. The other slots contribute transpositions. -/
@[expose] public section
namespace QINilpotent.PaperII.Koszul
open Module
open scoped RealInnerProductSpace

variable {U W I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [AddCommGroup W] [Module ℝ W] [Fintype I] {n k : ℕ}
    {X R : U →ₗ[ℝ] Module.End ℝ W} {b : OrthonormalBasis I ℝ U}

open Function

noncomputable def spin (x y z : U) : U :=
  (2:ℝ) • (⟪y,z⟫ • x - ⟪x,z⟫ • y)

theorem contract (b : OrthonormalBasis I ℝ U) (f : Alt U W k) (v : Fin k → U)
    (j : Fin k) (x : U) :
    ∑ i, ⟪b i,x⟫ • f (update v j (b i)) = f (update v j x) := by
  simp_rw [← f.map_update_smul]
  rw [← f.map_update_sum,b.sum_repr']

theorem diagonal (b : OrthonormalBasis I ℝ U) (f : Alt U W k) (v : Fin k → U)
    (j : Fin k) :
    ∑ i, f (update (update v j (b i)) j (spin (v j) (b i) (update v j (b i) j))) =
      (2 * ((Fintype.card I:ℝ) - 1)) • f v := by
  simp only [spin,update_self,update_idem,f.map_update_smul,f.map_update_sub,
    b.orthonormal.1,real_inner_self_eq_norm_sq,one_pow,one_smul,update_eq_self,
    ← Finset.smul_sum,Finset.sum_sub_distrib]
  simp_rw [real_inner_comm _ (v j)]
  rw [contract,update_eq_self,Finset.sum_const,Finset.card_univ,mul_smul,sub_smul,
    one_smul,Nat.cast_smul_eq_nsmul]

theorem off (b : OrthonormalBasis I ℝ U) (f : Alt U W k) (v : Fin k → U)
    (j l : Fin k) (h : j ≠ l) :
    ∑ i, f (update (update v j (b i)) l (spin (v j) (b i) (update v j (b i) l))) =
      -(2:ℝ) • f v := by
  have dup (i) : f (update (update v j (b i)) l (b i)) = 0 := by
    apply f.map_eq_zero_of_eq _ _ h
    simp [update_of_ne h]
  have changeSlots : update (update v l (v j)) j (v l) = v ∘ Equiv.swap j l := by
    funext a
    by_cases hj : a = j
    · simp [hj]
    by_cases hl : a = l
    · simp [hl,h.symm]
    simp [update_of_ne hj,update_of_ne hl,Equiv.swap_apply_of_ne_of_ne hj hl]
  simp only [update_of_ne h.symm,spin,f.map_update_smul,f.map_update_sub,dup,
    smul_zero,sub_zero,← Finset.smul_sum]
  simp_rw [update_comm h]
  rw [contract,changeSlots,f.map_swap v h,smul_neg,neg_smul]

theorem contribution (b : OrthonormalBasis I ℝ U) (f : Alt U W k) (v : Fin k → U)
    (j : Fin k) :
    ∑ i, ∑ l, f (update (update v j (b i)) l
      (spin (v j) (b i) (update v j (b i) l))) =
      (2 * ((Fintype.card I:ℝ) - k)) • f v := by
  rw [Finset.sum_comm]
  trans ∑ l : Fin k, ((if j = l then (2 * Fintype.card I:ℝ) • f v else 0) - (2:ℝ) • f v)
  · apply Finset.sum_congr rfl
    intro l _
    split
    · subst l
      rw [diagonal,mul_sub,mul_one,sub_smul]
    · rename_i h
      rw [off b f v j l h,zero_sub,neg_smul]
  rw [Finset.sum_sub_distrib,Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _),
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,mul_sub,sub_smul,
    mul_comm (2:ℝ) (k:ℝ),mul_smul (k:ℝ),Nat.cast_smul_eq_nsmul]

end QINilpotent.PaperII.Koszul
