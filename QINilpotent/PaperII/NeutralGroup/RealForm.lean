module

public import QINilpotent.PaperII.NeutralGroup.Character

/-! To compute the orientation character in the complex case,
take a maximal real subspace perpendicular to its image by J.
Its orthogonal complement is exactly that image. -/
@[expose] public section
namespace QINilpotent.PaperII.Rotations
open Module
open scoped RealInnerProductSpace InnerProduct
open scoped Submodule

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] {J : Module.End ℝ U} {P : Submodule ℝ U}

def RealPart (J : Module.End ℝ U) (P : Submodule ℝ U) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, ⟪x,J y⟫ = 0

theorem maximal_part (J : Module.End ℝ U) :
    ∃ P, RealPart J P ∧ ∀ Q, RealPart J Q → finrank ℝ Q ≤ finrank ℝ P := by
  classical
  let p (n : ℕ) := ∃ P, RealPart J P ∧ finrank ℝ P = n
  have a : p 0 := ⟨⊥,by intro x h y k; simp at h; simp [h],Submodule.finrank_eq_zero.mpr rfl⟩
  obtain ⟨P,h,e⟩ := Nat.findGreatest_spec (Nat.zero_le (finrank ℝ U)) a
  exact ⟨P,h,fun Q q => e.symm ▸ Nat.le_findGreatest (P := p) Q.finrank_le ⟨Q,q,rfl⟩⟩

omit [FiniteDimensional ℝ U] in
theorem RealPart.enlarge (h : RealPart J P) (s : ∀ x y, ⟪J x,y⟫ = -⟪x,J y⟫)
    {w : U} (a : w ∈ (P ⊔ P.map J)ᗮ) : RealPart J (P ⊔ ℝ ∙ w) := by
  have o (x : U) (k : x ∈ P) : ⟪w,J x⟫ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp a _ (Submodule.mem_sup_right ⟨x,k,rfl⟩)
  have f (x : U) (k : x ∈ P) : ⟪x,J w⟫ = 0 := by
    rw [← neg_eq_zero,← s,real_inner_comm,o x k]
  have e : ⟪w,J w⟫ = 0 := by
    have t := s w w
    rw [real_inner_comm] at t
    linarith
  intro u m v n
  obtain ⟨x,k,_,b,rfl⟩ := Submodule.mem_sup.mp m
  obtain ⟨y,l,_,c,rfl⟩ := Submodule.mem_sup.mp n
  obtain ⟨i,rfl⟩ := Submodule.mem_span_singleton.mp b
  obtain ⟨j,rfl⟩ := Submodule.mem_span_singleton.mp c
  simp only [map_add,map_smul,inner_add_right,inner_add_left,real_inner_smul_left,
    real_inner_smul_right,h x k y l,e,o y l,f x k,mul_zero,add_zero]

theorem real_form (s : ∀ x y, ⟪J x,y⟫ = -⟪x,J y⟫) (q : J * J = -1) :
    ∃ P : Submodule ℝ U, P.map J = Pᗮ ∧ 2 * finrank ℝ Pᗮ = finrank ℝ U := by
  obtain ⟨P,h,m⟩ := maximal_part J
  have e : P ⊔ P.map J = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    apply eq_bot_iff.mpr
    intro w a
    have g := Submodule.eq_of_le_of_finrank_le le_sup_left (m _ (h.enlarge s a))
    have t : w ∈ P := g.symm ▸ (Submodule.mem_sup_right
      (Submodule.subset_span (by simp : w ∈ ({w} : Set U))) : w ∈ P ⊔ ℝ ∙ w)
    exact (show w = 0 from inner_self_eq_zero.mp
      ((Submodule.mem_orthogonal _ _).mp a _ (Submodule.mem_sup_left t)))
  have l : P.map J ≤ Pᗮ := by
    rintro _ ⟨x,a,rfl⟩
    exact (P.mem_orthogonal _).mpr fun y b => h y b x a
  have t := Submodule.finrank_sup_add_finrank_inf_eq P (P.map J)
  rw [e,finrank_top] at t
  have z := P.finrank_add_finrank_orthogonal
  have k := Submodule.eq_of_le_of_finrank_le l (by omega)
  have f : P ≤ (P.map J).map J := by
    intro x a
    refine ⟨J (-x),⟨-x,P.neg_mem a,rfl⟩,?_⟩
    rw [← mul_apply_eq_comp,q,LinearMap.neg_apply,one_apply_eq_self,neg_neg]
  have b := (Submodule.finrank_mono f).trans (Submodule.finrank_map_le J _)
  have c := Submodule.finrank_map_le J P
  rw [k] at b c
  exact ⟨P,k,by omega⟩

end QINilpotent.PaperII.Rotations
