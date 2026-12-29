module

public import QINilpotent.PaperII.Pairs.Matching

/-! The bracket of a two-line space is a line. Keep one
non-zero generator, with its sign, throughout the selection. -/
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

structure Pair (e : ExpChart G L) (i : V →ₗ[ℝ] L) (α β : T →ₗ[ℝ] ℝ) (x y : V) : Prop where
  left : x ∈ hSpace T α
  right : y ∈ hSpace T β
  ne : e.ad (i x) (i y) ≠ 0

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem Pair.edge (h : Pair e i α β x y) : Edge e i α β := ⟨x,h.left,y,h.right,h.ne⟩

theorem Pair.span (h : Pair e i α β x y) (l : CompactCase.Lines H T)
    (hu : u ∈ faceSpace {α,β}) : ∃ r s : ℝ, u = r • x + s • y := by
  have t : faceSpace {α,β} ≤ (ℝ ∙ x) ⊔ (ℝ ∙ y) := by
    refine face_le ?_
    rintro γ (rfl|rfl)
    · rw [axis l h.left (left_ne h.ne)]; exact le_sup_left
    · rw [axis l h.right (right_ne h.ne)]; exact le_sup_right
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp (t hu)
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hv
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨r,s,rfl⟩

theorem Pair.bracket (h : Pair e i α β x y) (l : CompactCase.Lines H T)
    (hu : u ∈ faceSpace {α,β}) (hv : v ∈ faceSpace {α,β}) :
    e.ad (i u) (i v) ∈ ℝ ∙ e.ad (i x) (i y) := by
  obtain ⟨r,s,rfl⟩ := h.span l hu
  obtain ⟨t,p,rfl⟩ := h.span l hv
  refine Submodule.mem_span_singleton.mpr ⟨r*p-s*t,?_⟩
  simp only [map_add,map_smul,add_apply,smul_apply,ExpChart.ad_self H.smooth,
    ExpChart.ad_skew H.smooth (i y) (i x),smul_zero,zero_add,add_zero,smul_neg,smul_smul]
  module

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ L] in
theorem Pair.cross (h : Pair e i α β x y) (m : Matching e i σ)
    (g : γ ∉ ({α,β} : Set _)) (hv : v ∈ hSpace T γ) :
    e.ad (i v) (i x) = 0 ∧ e.ad (i v) (i y) = 0 := by
  constructor
  · by_contra n
    have d := m (show Edge e i γ α from ⟨_,hv,_,h.left,n⟩)
    exact g (Or.inr (add_right_cancel (d.trans ((add_comm β α).trans (m h.edge)).symm)))
  · by_contra n
    have d := m (show Edge e i γ β from ⟨_,hv,_,h.right,n⟩)
    exact g (Or.inl (add_right_cancel (d.trans (m h.edge).symm)))

end QINilpotent.PaperII.Pairs
