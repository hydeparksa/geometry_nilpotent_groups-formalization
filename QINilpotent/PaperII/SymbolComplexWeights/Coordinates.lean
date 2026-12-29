module

public import QINilpotent.PaperII.SymbolComplexWeights.Subspace

/-! Extraction of weights from a separating family of matrix coefficients. -/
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

theorem spectral_span {I : Type*} [Fintype I] (A : ι → End ℂ J) (S : Submodule ℂ J)
    (b : I → Dual ℂ J) (w : I → ι → ℝ)
    (ext : ∀ x y, (∀ j, b j x = b j y) → x = y)
    (stable : ∀ t, ∀ x ∈ S, A t x ∈ S)
    (coord : ∀ j t, ∀ x ∈ S, b j (A t x) = w j t * b j x)
    (U : Submodule ℂ J) (h : ∀ x ∈ S, ∀ σ, Eig A σ x → x ∈ U) : S ≤ U := by
  classical
  intro x a
  let R := Finset.univ.image w
  let s : (I → ℂ) → Prop := fun c => ∃ u ∈ S, ∀ j, b j u = c j
  have v (θ : ι → ℝ) (t : ι) (z : ℂ) (_ : (θ t : ℂ) - z ≠ 0)
      (c) (l : s c) : s (fun j => ((θ t : ℂ) - z)⁻¹ * ((w j t : ℂ)-z) * c j) := by
    obtain ⟨u,i,g⟩ := l
    refine ⟨((θ t : ℂ)-z)⁻¹ • (A t u - z • u), S.smul_mem _ (S.sub_mem (stable _ _ i)
      (S.smul_mem _ i)),?_⟩
    intro j
    rw [map_smul,map_sub,map_smul,coord j t _ i,g,smul_eq_mul,smul_eq_mul,← sub_mul,← mul_assoc]
  have z : s (fun j => b j x) := ⟨x,a,fun _ => rfl⟩
  have k (θ : ι → ℝ) : ∃ u ∈ S, Eig A θ u ∧ (∀ j, w j = θ → b j u = b j x) ∧
      ∀ j, w j ≠ θ → b j u = 0 := by
    obtain ⟨c,⟨u,l,r⟩,p,g⟩ := isolate w s θ (v θ) R z
    have d j n := (r j).trans (g j (Finset.mem_image_of_mem _ (Finset.mem_univ _)) n)
    refine ⟨u,l,?_,fun _ e => (r _).trans (p _ e),d⟩
    intro t
    apply ext
    intro j
    rw [coord _ _ _ l,map_smul,smul_eq_mul]
    by_cases q : w j = θ
    · rw [q]
    rw [d _ q,mul_zero,mul_zero]
  choose u m e p d using k
  have eq : ∑ θ ∈ R, u θ = x := by
    apply ext
    intro j
    rw [map_sum,Finset.sum_eq_single_of_mem (w j) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (fun z _ t => d z j (Ne.symm t)),p _ _ rfl]
  rw [← eq]
  exact U.sum_mem fun σ _ => h _ (m σ) _ (e σ)

end SymbolComplex

end QINilpotent.PaperII
