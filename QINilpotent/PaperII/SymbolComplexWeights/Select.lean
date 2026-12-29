module

public import QINilpotent.PaperII.SymbolComplexWeights.Frame

/-! Successive linear factors isolate one joint weight on any finite set of coordinates. -/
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

theorem isolate {I : Type*} (w : I → ι → ℝ) (s : (I → ℂ) → Prop)
    (θ : ι → ℝ)
    (step : ∀ t : ι, ∀ z : ℂ, (θ t : ℂ) - z ≠ 0 → ∀ a, s a →
      s (fun j => ((θ t : ℂ) - z)⁻¹ * ((w j t : ℂ)-z) * a j)) (F : Finset (ι → ℝ)) {a : I → ℂ} (h : s a) :
    ∃ b, s b ∧ (∀ j, w j = θ → b j = a j) ∧ ∀ j, w j ∈ F → w j ≠ θ → b j = 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨a,h,fun _ _ => rfl,by simp⟩
  | @insert δ F _ ih =>
    obtain ⟨b,t,m,k⟩ := ih
    by_cases v : θ = δ
    · subst δ
      refine ⟨b,t,m,?_⟩
      intro j e n
      exact k _ ((Finset.mem_insert.mp e).resolve_left n) n
    obtain ⟨i,u⟩ := Function.ne_iff.mp v
    have d : (θ i : ℂ) - δ i ≠ 0 := sub_ne_zero.mpr (fun h => u (Complex.ofReal_injective h))
    refine ⟨_,step i (δ i) d b t,?_,?_⟩
    · intro j e
      rw [e,m j e,inv_mul_cancel₀ d,one_mul]
    intro j e n
    rcases Finset.mem_insert.mp e with l|l
    · rw [l,sub_self,mul_zero,zero_mul]
    rw [k _ l n,mul_zero]

omit [FiniteDimensional ℂ E] in
theorem Spectrum.detect (f : Spectrum A) {x : E} (θ : ι → ℝ)
    (h : ∀ j, f.wt j ≠ θ → f.basis.coord j x = 0) : Eig A θ x := by
  intro t
  apply f.basis.repr.injective
  ext j
  change f.basis.coord j (A t x) = f.basis.coord j ((θ t : ℂ) • x)
  rw [f.coord j t,map_smul,smul_eq_mul]
  by_cases z : f.wt j = θ
  · rw [z]
  rw [h _ z,mul_zero,mul_zero]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem Spectrum.lift (f : Spectrum A) (p : E →ₗ[ℂ] F)
    (n : ∀ t x, p (A t x) = B t (p x))
    (S : Submodule ℂ E) (m : ∀ t, ∀ u ∈ S, A t u ∈ S) {y : F}
    (h : Eig B θ y) (a : x ∈ S) (e : p x = y) : ∃ z ∈ S, Eig A θ z ∧ p z = y := by
  classical
  let s : (Fin (finrank ℂ E) → ℂ) → Prop := fun b =>
    ∃ u ∈ S, p u = y ∧ ∀ j, f.basis.coord j u = b j
  have q (t : ι) (z : ℂ) (v : (θ t : ℂ) - z ≠ 0)
      (b) (l : s b) : s (fun j => ((θ t : ℂ) - z)⁻¹ * ((f.wt j t : ℂ)-z) * b j) := by
    obtain ⟨u,i,g,w⟩ := l
    refine ⟨((θ t : ℂ)-z)⁻¹ • (A t u - z • u), S.smul_mem _ (S.sub_mem (m _ _ i)
      (S.smul_mem _ i)),?_,?_⟩
    · rw [map_smul,map_sub,n,map_smul,g,h t,← sub_smul,inv_smul_smul₀ v]
    intro j
    rw [map_smul,map_sub,map_smul,f.coord j t,w,smul_eq_mul,smul_eq_mul,← sub_mul,← mul_assoc]
  have z : s (fun j => f.basis.coord j x) := ⟨x,a,e,fun _ => rfl⟩
  obtain ⟨b,⟨u,i,k,w⟩,_,d⟩ := isolate f.wt s θ q (Finset.univ.image f.wt) z
  exact ⟨u,i,f.detect _ (fun j v => (w _).trans (d _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) v)),k⟩

end SymbolComplex

end QINilpotent.PaperII
