module

public import QINilpotent.PaperII.SymbolComplexWeights.Select

/-! Lifting an eigenvector using only the finite set of weights in a representative. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Presentation
open scoped TensorProduct

variable {E Y W : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]
    {j k n q : ℕ}
variable {ι : Type*} {A : ι → End ℂ E} {θ : ι → ℝ}

theorem filter_sum (θ : ι → ℝ) (v : Fin n → E) (b : Fin n → ι → ℝ)
    (eig : ∀ i, Eig A (b i) (v i)) (D : E → Prop)
    (step : ∀ t z, (θ t : ℂ) - z ≠ 0 → ∀ u, D u →
      D (((θ t : ℂ)-z)⁻¹ • (A t u - z • u)))
    (d : Fin n → ℂ) (i : D (∑ j, d j • v j)) :
    ∃ c : Fin n → ℂ, D (∑ j, c j • v j) ∧ ∀ j, b j ≠ θ → c j = 0 := by
  classical
  let s := fun c : Fin n → ℂ => D (∑ j, c j • v j)
  have f (t : ι) (z : ℂ) (h : (θ t : ℂ)-z ≠ 0) (c) (k : s c) :
      s (fun j => ((θ t : ℂ)-z)⁻¹ * ((b j t : ℂ)-z) * c j) := by
    have r := step t z h _ k
    unfold s
    convert r using 1
    rw [map_sum,Finset.smul_sum,← Finset.sum_sub_distrib,Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,eig j t,smul_smul,smul_smul,← sub_smul,smul_smul]
    congr 1
    dsimp
    ring
  obtain ⟨a,p,_,k⟩ := isolate b s θ f (Finset.univ.image b) i
  exact ⟨a,p,fun j => k _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩

theorem filter_span {J : Type*} (P : J → E → Prop) (b : J → ι → ℝ)
    (e : ∀ j u, P j u → Eig A (b j) u) (l : Function.Injective b)
    (j : J) (D : E → Prop) (step : ∀ t z, (b j t : ℂ) - z ≠ 0 → ∀ u, D u →
      D (((b j t : ℂ)-z)⁻¹ • (A t u - z • u)))
    {u : E} (m : u ∈ Submodule.span ℂ {z | ∃ k, P k z}) (p : D u) :
    ∃ v ∈ Submodule.span ℂ {z | P j z}, D v := by
  classical
  obtain ⟨n,d,g,rfl⟩ := Submodule.mem_span_set'.mp m
  choose w h using (show ∀ i, ∃ k, P k (g i).val from fun i => (g i).property)
  obtain ⟨c,a,t⟩ := filter_sum (b j) (fun i => (g i).val) (fun i => b (w i))
    (fun i => e _ _ (h i)) D step d p
  refine ⟨_,Submodule.sum_mem _ (fun i _ => ?_),a⟩
  by_cases r : w i = j
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by rw [← r];exact h i))
  rw [t i (fun q => r (l q)),zero_smul]
  exact Submodule.zero_mem _

end SymbolComplex.Presentation

end QINilpotent.PaperII
