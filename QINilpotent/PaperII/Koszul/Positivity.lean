module

public import QINilpotent.PaperII.Koszul.Identity

/-! A pointwise positivity argument avoids choosing a metric on the space of alternating maps. -/
@[expose] public section
namespace QINilpotent.PaperII.Koszul
open Module
open scoped RealInnerProductSpace

variable {U W I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Fintype I] {n k : ℕ}
    {X R : U →ₗ[ℝ] Module.End ℝ W} {b : OrthonormalBasis I ℝ U}

def Adjoints (X R : U →ₗ[ℝ] Module.End ℝ W) : Prop :=
  ∀ u v w, ⟪X u v,w⟫ = ⟪v,R u w⟫

theorem pairing (h : Adjoints X R) (b : OrthonormalBasis I ℝ U) (x : W) :
    ⟪positive b X R x,x⟫ = ∑ i, ⟪R (b i) x,R (b i) x⟫ := by
  simp only [positive,sum_inner,h _ _ _]

theorem highest (h : Adjoints X R) {x : W} (e : positive b X R x = 0) (u : U) :
    R u x = 0 := by
  have z := (pairing h b x).symm.trans (by rw [e,inner_zero_left])
  have t (i : I) := inner_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => real_inner_self_nonneg)).mp z i
      (Finset.mem_univ _))
  rw [← b.sum_repr' u,map_sum,LinearMap.sum_apply]
  simp [t]

theorem no_kernel (h : Adjoints X R) {x : W} {a : ℝ} (p : 0 < a)
    (e : positive b X R x + a • x = 0) : x = 0 := by
  by_contra n
  have q : 0 < ⟪positive b X R x + a • x,x⟫ := by
    rw [inner_add_left,real_inner_smul_left,pairing h]
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => real_inner_self_nonneg)
      (mul_pos p (real_inner_self_pos.mpr n))
  rw [e,inner_zero_left] at q
  exact lt_irrefl _ q

theorem closed [FiniteDimensional ℝ U] (h : Adjoints X R)
    {μ : ℝ} (p : 0 < μ) {f : Alt U W (k+1)} (a : Mixed X R μ f)
    (z : down b X k f = 0) (d : down b X (k+1) (up R (k+1) f) = 0) : f = 0 := by
  by_cases t : finrank ℝ U < k+1
  · exact beyond t _
  have g : ((k+1:ℕ):ℝ) ≤ (Fintype.card I:ℝ) := by
    rw [finrank_eq_card_basis b.toBasis,not_lt] at t
    exact_mod_cast t
  apply AlternatingMap.ext
  intro v
  have e := (identity a b v).symm
  rw [z,d,map_zero,zero_apply,add_zero] at e
  apply no_kernel h _ e
  exact mul_pos (by positivity)
    (add_pos_of_pos_of_nonneg p (mul_nonneg (by norm_num) (sub_nonneg.mpr g)))

end QINilpotent.PaperII.Koszul
