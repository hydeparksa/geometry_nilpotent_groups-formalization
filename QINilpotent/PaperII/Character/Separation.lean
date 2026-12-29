module

public import QINilpotent.PaperII.Bigrading.Power

/-! An eigenspace in a span is spanned by the generators of that
weight. This also proves exactness on passing to a single weight. -/
@[expose] public section
namespace QINilpotent.PaperII.Character
open Module Set Parity Bigrading
open scoped ContDiff

variable {E F ι : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {A : End ℝ E} {B : End ℝ F} {μ : ι → Parity.Degree} {p : Parity.Degree}

theorem eigen_le {v : ι → E} (h : ∀ i, A (v i) = code (μ i) • v i)
    {S : Submodule ℝ E} (g : ∀ i, μ i = p → v i ∈ S) :
    Submodule.span ℝ (range v) ⊓ A.eigenspace (code p) ≤ S := by
  let R := A.eigenspace (code p)
  let T := ⨆ r ∈ ({code p}ᶜ : Set ℝ), A.eigenspace r
  have dis : Disjoint R T :=
    (End.eigenspaces_iSupIndep A).disjoint_biSup (by simp)
  have incl : Submodule.span ℝ (range v) ≤ (S ⊓ R) ⊔ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have d := End.mem_eigenspace_iff.mpr (h i)
    by_cases t : μ i = p
    · rw [t] at d
      exact Submodule.mem_sup_left ⟨g i t,d⟩
    exact Submodule.mem_sup_right
      (Submodule.mem_iSup_of_mem (code (μ i)) (Submodule.mem_iSup_of_mem
        (show code (μ i) ∈ ({code p}ᶜ : Set ℝ) from fun e => t (code_injective e)) d))
  rintro x ⟨hx,ex⟩
  obtain ⟨y,⟨ys,yr⟩,z,zt,rfl⟩ := Submodule.mem_sup.mp (incl hx)
  have zr : z ∈ R := by simpa using R.sub_mem ex yr
  rwa [Submodule.disjoint_def.mp dis _ zr zt,add_zero]

theorem eigen_rank [Fintype ι] (b : Basis ι ℝ E) (h : ∀ i, A (b i) = code (μ i) • b i)
    (p : Parity.Degree) : finrank ℝ (A.eigenspace (code p)) = Fintype.card {i // μ i = p} := by
  let g : {i // μ i = p} → ι := Subtype.val
  have eq : A.eigenspace (code p) = Submodule.span ℝ (range (b ∘ g)) := by
    apply le_antisymm
    · conv_lhs => rw [← top_inf_eq (A.eigenspace _), ← b.span_eq]
      exact eigen_le h fun i e => Submodule.subset_span ⟨⟨i,e⟩,rfl⟩
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,e⟩,rfl⟩
    exact End.mem_eigenspace_iff.mpr (show A (b i) = _ by rw [h,e]; rfl)
  rw [eq, finrank_span_eq_card (b.linearIndependent.comp g Subtype.val_injective)]

theorem eigen_map (b : Basis ι ℝ E) (h : ∀ i, A (b i) = code (μ i) • b i)
    (d : E →ₗ[ℝ] F) (e : ∀ x, d (A x) = B (d x)) (p : Parity.Degree) :
    (A.eigenspace (code p)).map d = LinearMap.range d ⊓ B.eigenspace (code p) := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨⟨_,rfl⟩,End.mem_eigenspace_iff.mpr ?_⟩
    rw [← e,End.mem_eigenspace_iff.mp hx,map_smul]
  have r : LinearMap.range d = Submodule.span ℝ (range (d ∘ b)) := by
    rw [range_comp,Submodule.span_image,b.span_eq,Submodule.map_top]
  rw [r]
  apply eigen_le (μ := μ)
  · intro j
    rw [Function.comp_apply,← e,h,map_smul]
  intro j eq
  exact ⟨_,End.mem_eigenspace_iff.mpr (by rw [h,eq]),rfl⟩

end QINilpotent.PaperII.Character
