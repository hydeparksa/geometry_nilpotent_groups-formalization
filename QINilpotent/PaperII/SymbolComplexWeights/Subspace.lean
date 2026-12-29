module

public import QINilpotent.PaperII.SymbolComplexWeights.Select

/-! Every invariant subspace is spanned by simultaneous eigenvectors lying in it. -/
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

omit [FiniteDimensional ℂ E]

theorem Spectrum.coord_ext (f : Spectrum A)
    (h : ∀ j, f.basis.coord j x = f.basis.coord j y) : x = y := by
  apply f.basis.repr.injective
  ext j
  exact h j

theorem Spectrum.select (f : Spectrum A) (S : Submodule ℂ E)
    (m : ∀ t, ∀ u ∈ S, A t u ∈ S) (a : x ∈ S) (θ : ι → ℝ) :
    ∃ z ∈ S, Eig A θ z ∧ (∀ j, f.wt j = θ → f.basis.coord j z = f.basis.coord j x) ∧
      ∀ j, f.wt j ≠ θ → f.basis.coord j z = 0 := by
  classical
  let s : (Fin (finrank ℂ E) → ℂ) → Prop := fun b =>
    ∃ u ∈ S, ∀ j, f.basis.coord j u = b j
  have q (t : ι) (z : ℂ) (_ : (θ t : ℂ) - z ≠ 0)
      (b) (l : s b) : s (fun j => ((θ t : ℂ) - z)⁻¹ * ((f.wt j t : ℂ)-z) * b j) := by
    obtain ⟨u,i,w⟩ := l
    refine ⟨((θ t : ℂ)-z)⁻¹ • (A t u - z • u), S.smul_mem _ (S.sub_mem (m _ _ i)
      (S.smul_mem _ i)),?_⟩
    intro j
    rw [map_smul,map_sub,map_smul,f.coord j t,w,smul_eq_mul,smul_eq_mul,← sub_mul,← mul_assoc]
  have z : s (fun j => f.basis.coord j x) := ⟨x,a,fun _ => rfl⟩
  obtain ⟨b,⟨u,i,w⟩,p,d⟩ := isolate f.wt s θ q (Finset.univ.image f.wt) z
  have v j h := (w j).trans (d _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) h)
  exact ⟨u,i,f.detect _ v,fun _ h => (w _).trans (p _ h),v⟩

theorem Spectrum.extract (f : Spectrum A) (S : Submodule ℂ E)
    (m : ∀ t, ∀ u ∈ S, A t u ∈ S) (a : x ∈ S) (U : Submodule ℂ E)
    (h : ∀ σ u, u ∈ S → Eig A σ u → u ∈ U) : x ∈ U := by
  classical
  choose v s e p d using f.select S m a
  let W := Finset.univ.image f.wt
  have eq : ∑ θ ∈ W, v θ = x := by
    apply f.coord_ext
    intro j
    rw [map_sum,Finset.sum_eq_single_of_mem (f.wt j) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (fun z _ t => d z j (Ne.symm t)),p _ _ rfl]
  rw [← eq]
  exact U.sum_mem fun σ _ => h _ _ (s σ) (e σ)

theorem Spectrum.test (f : Spectrum A) (w : Dual ℂ E) (h : ∀ j, w (f.basis j) = 0) : w = 0 :=
  f.basis.ext h

theorem Spectrum.eigen_row (f : Spectrum A) (θ : ι → ℝ)
    (h : ∀ j, f.wt j ≠ θ → w (f.basis j) = 0) : RowEig A θ w := by
  intro t
  have v : w.comp (A t) = (θ t : ℂ) • w := by
    apply f.basis.ext
    intro j
    rw [LinearMap.comp_apply,f.eig j t,map_smul,LinearMap.smul_apply]
    by_cases q : f.wt j = θ
    · rw [q]
    rw [h _ q,smul_zero,smul_zero]
  exact LinearMap.congr_fun v

end SymbolComplex

end QINilpotent.PaperII
