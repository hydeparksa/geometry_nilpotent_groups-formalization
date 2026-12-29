module

public import QINilpotent.PaperII.Neutral.Basis

/-! Cutting a graded subalgebra into its positive, neutral and negative subspaces. -/
@[expose] public section
namespace QINilpotent.PaperII.Neutral
open Module Forms Homology Cut Set
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {m n s : ℕ} {x y : L} {M N P : Submodule ℝ L}
    {C : Chain L n} {u : Fin n → L} {p : Fin s → L}
    {G V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    {A : L →L[ℝ] L} {r t : ℝ} {w : Fin s → ℝ} {W : Submodule ℝ L}

def Diagonal (e : ExpChart G L) (i : V →ₗ[ℝ] L) (A : L →L[ℝ] L) (M : Submodule ℝ L) : Prop :=
  M ≤ Submodule.span ℝ (directions e i A M univ)

omit [FiniteDimensional ℝ L]

theorem Diagonal.select (d : Diagonal e i A M) (S : Set ℝ) :
    Submodule.span ℝ (directions e i A M S) = M ⊓ band A S := by
  let R := Submodule.span ℝ (directions e i A M S)
  have incl : R ≤ M ⊓ band A S := by
    apply Submodule.span_le.mpr
    rintro x ⟨hx,_,r,hr,he⟩
    exact ⟨hx,in_band hr he⟩
  have split : M ≤ R ⊔ band A Sᶜ := by
    refine d.trans (Submodule.span_le.mpr ?_)
    rintro x ⟨hx,hg,r,_,he⟩
    by_cases h : r ∈ S
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨hx,hg,r,h,he⟩)
    · exact Submodule.mem_sup_right (in_band (mem_compl h) he)
  refine le_antisymm incl ?_
  rintro x ⟨hx,hb⟩
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp (split hx)
  have f : z ∈ band A S := ((band A S).add_mem_iff_right (incl hy).2).mp hb
  rwa [Submodule.disjoint_def.mp (band_disjoint A disjoint_compl_right) z f hz,add_zero]

theorem Diagonal.full (d : Diagonal e i A M) :
    ∃ W, M ⊓ eig A 0 ≤ W ∧ Below A (M ⊓ eig A 0) W ∧ (M ⊓ band A (Ioi 0)) ⊔ W = M := by
  refine ⟨M ⊓ band A (Iic 0),inf_le_inf_left _ (in_band le_rfl),?_,?_⟩
  · rw [← d.select]
    apply Submodule.span_le.mpr
    rintro x ⟨hx,_,r,hr,he⟩
    apply Submodule.subset_span
    rcases (show r ≤ 0 from hr).eq_or_lt with rfl|lt
    · exact .inl ⟨hx,he⟩
    · exact .inr ⟨r,lt,he⟩
  · refine le_antisymm (sup_le inf_le_left inf_le_left) (d.trans (Submodule.span_le.mpr ?_))
    rintro x ⟨hx,_,r,_,he⟩
    rcases lt_or_ge 0 r with h|h
    · exact Submodule.mem_sup_left ⟨hx,in_band h he⟩
    · exact Submodule.mem_sup_right ⟨hx,in_band h he⟩

end QINilpotent.PaperII.Neutral
