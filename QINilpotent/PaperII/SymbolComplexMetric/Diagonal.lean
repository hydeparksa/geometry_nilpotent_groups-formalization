module

public import QINilpotent.PaperII.SymbolComplexMetric.Dual

/-! Simultaneous spectral decomposition for an arbitrary commuting family of Hermitian operators. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest
open scoped TensorProduct ComplexConjugate

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {M : Type*} [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M]
namespace RealPair
variable (B : RealPair E)

variable [FiniteDimensional ℝ E] {ι : Type*} {A : ι → End ℂ (Vec E)}

omit [FiniteDimensional ℝ E] in
theorem real_eigen {X : End ℂ (Vec E)} (s : B.Symmetric X)
    {x : Vec E} {t : ℂ} (n : x ≠ 0) (e : X x = t • x) : (t.re : ℂ) = t := by
  have y := s x x
  rw [e,B.h_smul,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul] at y
  exact Complex.conj_eq_iff_re.mp (mul_right_cancel₀ (B.h_ne n) y)

theorem common (s : ∀ t, B.Symmetric (A t))
    (p : ∀ i j x, A i (A j x) = A j (A i x)) (S : Submodule ℂ (Vec E)) (n : S ≠ ⊥)
    (m : ∀ i, ∀ x ∈ S, A i x ∈ S) : ∃ θ x, x ∈ S ∧ x ≠ 0 ∧ Eig A θ x := by
  classical
  let Q : ℕ → Prop := fun k => ∃ T : Submodule ℂ (Vec E), T ≤ S ∧ T ≠ ⊥ ∧
    (∀ i, ∀ x ∈ T, A i x ∈ T) ∧ finrank ℂ T = k
  have e : ∃ k, Q k := ⟨_,S,le_rfl,n,m,rfl⟩
  obtain ⟨T,a,b,d,r⟩ := Nat.find_spec e
  have u : Nontrivial T := Submodule.nontrivial_iff_ne_bot.mpr b
  obtain ⟨x,hx,v⟩ := Submodule.exists_mem_ne_zero_of_ne_bot b
  have t (i) : ∃ c : ℝ, A i x = (c : ℂ) • x := by
    obtain ⟨c,l⟩ := Module.End.exists_eigenvalue ((A i).restrict (d i))
    obtain ⟨z,k⟩ := l.exists_hasEigenvector
    let W := T ⊓ (A i).eigenspace c
    have q : z.val ≠ 0 := fun h => k.2 (Subtype.ext h)
    have w : A i z.val = c • z.val := congrArg Subtype.val k.apply_eq_smul
    have e₀ : W ≠ ⊥ := fun h => q ((Submodule.mem_bot ℂ).mp
      (h ▸ (show z.val ∈ W from ⟨z.property,End.mem_eigenspace_iff.mpr w⟩)))
    have stable (j) (y) (h : y ∈ W) : A j y ∈ W :=
      ⟨d j _ h.1,End.mem_eigenspace_iff.mpr (by rw [p,End.mem_eigenspace_iff.mp h.2,map_smul])⟩
    have eq : W = T := Submodule.eq_of_le_of_finrank_le inf_le_left
      (r ▸ Nat.find_min' e ⟨W,inf_le_left.trans a,e₀,stable,rfl⟩)
    have y : x ∈ W := eq.symm ▸ hx
    refine ⟨c.re,?_⟩
    rw [B.real_eigen (s i) q w]
    exact End.mem_eigenspace_iff.mp y.2
  choose θ f using t
  exact ⟨θ,x,a hx,v,f⟩

theorem diagonal (s : ∀ t, B.Symmetric (A t))
    (p : ∀ i j x, A i (A j x) = A j (A i x)) : Diagonal A := by
  let S := Submodule.span ℂ {z | ∃ θ, Eig A θ z}
  have m (i) (x) (h : x ∈ S) : A i x ∈ S := by
    suffices S ≤ S.comap (A i) from this h
    apply Submodule.span_le.mpr
    rintro z ⟨θ,k⟩
    change A i z ∈ S
    rw [k i]
    exact S.smul_mem _ (Submodule.subset_span ⟨_,k⟩)
  by_contra v
  obtain ⟨θ,x,h,n,t⟩ := B.common s p (B.orth S) (B.orth_ne v) (fun i z h y hy => by
    rw [← s i]
    exact h _ (m i y hy))
  exact B.h_ne n (h _ (Submodule.subset_span ⟨θ,t⟩))

end RealPair

end SymbolComplex

end QINilpotent.PaperII
