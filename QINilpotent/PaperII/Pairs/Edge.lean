module

public import QINilpotent.PaperII.Compact.Lines
public import QINilpotent.PaperII.Cut.Selection

/-! An edge joins two horizontal weights whose lines have a
non-zero bracket. Its sum determines either endpoint from the other. -/
@[expose] public section
namespace QINilpotent.PaperII.Pairs
open Module Filter Topology Set Metric Variation Adapted Homology Retract MatrixGroup Roots Orbit Centre CompactCase
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {T : Submodule ℝ (V →L[ℝ] V)} {α β : T →ₗ[ℝ] ℝ}
    {γ δ σ τ : T →ₗ[ℝ] ℝ} {Y Z : T} {x y u v w : V} {z : L}
    {S R : Set (T →ₗ[ℝ] ℝ)} {E : Submodule ℝ V} {M U : Submodule ℝ L}

def Edge (e : ExpChart G L) (i : V →ₗ[ℝ] L) (α β : T →ₗ[ℝ] ℝ) :=
  ∃ x ∈ hSpace T α, ∃ y ∈ hSpace T β, e.ad (i x) (i y) ≠ 0

def ends (e : ExpChart G L) (i : V →ₗ[ℝ] L) (σ : T →ₗ[ℝ] ℝ) :=
  {α | ∃ β, Edge e i α β ∧ α + β = σ}

def sums (e : ExpChart G L) (i : V →ₗ[ℝ] L) (T : Submodule ℝ (V →L[ℝ] V)) :=
  {σ : T →ₗ[ℝ] ℝ | ∃ α β, Edge e i α β ∧ α + β = σ}

section
omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ L]

theorem left_ne (h : e.ad (i x) (i y) ≠ 0) : x ≠ 0 := by
  rintro rfl
  simp at h

theorem right_ne (h : e.ad (i x) (i y) ≠ 0) : y ≠ 0 := by
  rintro rfl
  simp at h

theorem Edge.left (h : Edge e i α β) : α ∈ hWeights T := by
  obtain ⟨_,hx,_,_,n⟩ := h
  exact mem_weights.mpr ⟨_,hx,left_ne n⟩

theorem Edge.right (h : Edge e i α β) : β ∈ hWeights T := by
  obtain ⟨_,_,_,hy,n⟩ := h
  exact mem_weights.mpr ⟨_,hy,right_ne n⟩

theorem Edge.flip (h : Edge e i α β) (H : Stratified e D i c) : Edge e i β α := by
  obtain ⟨x,hx,y,hy,n⟩ := h
  exact ⟨y,hy,x,hx,by rw [ExpChart.ad_skew H.smooth,neg_ne_zero]; exact n⟩

theorem ends_sub : ends e i σ ⊆ hWeights T := by
  rintro α ⟨β,h,_⟩
  exact h.left

end

theorem axis (l : CompactCase.Lines H T) (hx : x ∈ hSpace T α) (nx : x ≠ 0) :
    hSpace T α = ℝ ∙ x := by
  symm
  apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
  rw [finrank_span_singleton nx,l.rank _ (mem_weights.mpr ⟨x,hx,nx⟩)]

theorem Edge.distinct (h : Edge e i α β) (l : CompactCase.Lines H T) : α ≠ β := by
  rintro rfl
  obtain ⟨x,hx,y,hy,n⟩ := h
  rw [axis l hx (left_ne n)] at hy
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [map_smul,map_smul,ExpChart.ad_self H.smooth,smul_zero] at n
  exact n rfl

end QINilpotent.PaperII.Pairs
