module

public import QINilpotent.PaperII.SymbolComplexWeights.Subspace

/-! A vector of prescribed weight is spanned by homogeneous generators of that same weight. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest
open scoped TensorProduct

variable {ι E F J : Type*}
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup J] [Module ℂ J]
    {A : ι → End ℂ E} {B : ι → End ℂ F}
    {σ₁ σ₂ θ κ μ ν δ : ι → ℝ} {x y : E} {w : Dual ℂ E}

omit [FiniteDimensional ℂ E] in
theorem Spectrum.mask (f : Spectrum A) (ν : ι → ℝ) :
    ∃ P : End ℂ E, (∀ ⦃x⦄, Eig A ν x → P x = x) ∧
      ∀ ⦃θ x⦄, θ ≠ ν → Eig A θ x → P x = 0 := by
  classical
  let P := f.basis.constr ℂ (fun j => if f.wt j = ν then f.basis j else 0)
  have p (j) : P (f.basis j) = if f.wt j = ν then f.basis j else 0 :=
    f.basis.constr_basis ℂ _ _
  refine ⟨P,?_,?_⟩
  · intro x a
    rw [← f.basis.sum_repr x,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,p]
    by_cases v : f.basis.coord j x = 0
    · change f.basis.repr x j = 0 at v
      rw [v,zero_smul,zero_smul]
    rw [ite_eq_left_iff.mpr (fun z => (z (a.pair (f.coord j) v).symm).elim)]
  intro θ x e a
  rw [← f.basis.sum_repr x,map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul,p]
  by_cases v : f.basis.coord j x = 0
  · change f.basis.repr x j = 0 at v
    rw [v,zero_smul]
  rw [← a.pair (f.coord j) v,ite_eq_right_iff.mpr (fun z => (e z).elim),smul_zero]

omit [FiniteDimensional ℂ E] in
theorem Spectrum.homogeneous (f : Spectrum A) (T : (ι → ℝ) → E → Prop)
    (s : Submodule.span ℂ {z | ∃ ν, T ν z} = ⊤)
    (e : ∀ ⦃ν z⦄, T ν z → Eig A ν z) (u : Eig A θ x) (S : Submodule ℂ E)
    (p : ∀ z, T θ z → z ∈ S) : x ∈ S := by
  obtain ⟨P,b,d⟩ := f.mask θ
  have t : Submodule.span ℂ {z | ∃ ν, T ν z} ≤ S.comap P := by
    refine Submodule.span_le.mpr ?_
    rintro z ⟨ν,h⟩
    change P z ∈ S
    by_cases v : ν = θ
    · subst ν
      rw [b (e h)]
      exact p z h
    rw [d v (e h)]
    exact S.zero_mem
  rw [s] at t
  exact b u ▸ (show P x ∈ S from t Submodule.mem_top)

end SymbolComplex

end QINilpotent.PaperII
