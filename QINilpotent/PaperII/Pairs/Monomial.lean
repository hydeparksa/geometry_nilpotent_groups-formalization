module

public import QINilpotent.PaperII.Pairs.Single
public import QINilpotent.PaperII.Two.Conclusion

/-! With just two lines all blocks are monomial. Irreducibility
gives an exchange and the symmetric centre scales each line
independently. -/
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

theorem Pair.monomial (h : Pair e i α β x y) (l : CompactCase.Lines H T)
    (top : faceSpace {α,β} = ⊤) (a : V ≃ₗ[ℝ] V) (ma : a ∈ fullGroup H.horizontal) :
    Two.Monomial a x y := by
  obtain ⟨γ,hg⟩ := image_weight l ma h.left (left_ne h.ne)
  obtain ⟨δ,hd⟩ := image_weight l ma h.right (right_ne h.ne)
  obtain ⟨A,m⟩ := realisation (H := H) ma
  have n : e.ad (i (a x)) (i (a y)) ≠ 0 := by
    rw [← show A (i x) = i (a x) from (lifts m).first x,
      ← show A (i y) = i (a y) from (lifts m).first y,← Homology.bracket m]
    exact (map_ne_zero_iff A (Assignment.linear_injective m)).mpr h.ne
  have k : Edge e i γ δ := ⟨_,hg,_,hd,n⟩
  have d := k.distinct l
  rcases contains_weight l top k.left with rfl|rfl <;>
    rcases contains_weight l top k.right with rfl|rfl
  · exact (d rfl).elim
  · rw [axis l h.left (left_ne h.ne)] at hg
    rw [axis l h.right (right_ne h.ne)] at hd
    obtain ⟨r,f⟩ := Submodule.mem_span_singleton.mp hg
    obtain ⟨s,g⟩ := Submodule.mem_span_singleton.mp hd
    exact ⟨r,s,Or.inl ⟨f.symm,g.symm⟩⟩
  · rw [axis l h.right (right_ne h.ne)] at hg
    rw [axis l h.left (left_ne h.ne)] at hd
    obtain ⟨r,f⟩ := Submodule.mem_span_singleton.mp hg
    obtain ⟨s,g⟩ := Submodule.mem_span_singleton.mp hd
    exact ⟨r,s,Or.inr ⟨f.symm,g.symm⟩⟩
  · exact (d rfl).elim

theorem Pair.plane (h : Pair e i α β x y) (l : CompactCase.Lines H T)
    (top : faceSpace {α,β} = ⊤) : Bigrading.Plane H x y := by
  have d := h.edge.distinct l
  refine ⟨left_ne h.ne,fun v => h.span l (top.symm ▸ Submodule.mem_top),?_,?_⟩
  · intro s t hs ht
    obtain ⟨X,p,q⟩ := dual l h.edge.left h.edge.right d
    obtain ⟨Y,r,u⟩ := dual l h.edge.right h.edge.left d.symm
    obtain ⟨a,m,f⟩ := flow_exists l (Real.log s • X + Real.log t • Y)
    exact ⟨a,m,by rw [f h.left]; simp [p,u,Real.exp_log hs],
      by rw [f h.right]; simp [q,r,Real.exp_log ht]⟩
  · by_contra! no
    apply space_proper h.edge.right d
    refine (l.irr _ ?_).resolve_left (show hSpace T α ≠ ⊥ from h.edge.left)
    intro a ma
    obtain ⟨r,s,⟨f,_⟩|k⟩ := h.monomial l top a ma
    · have eq := axis l h.left (left_ne h.ne)
      rw [eq,Submodule.map_span,Set.image_singleton]
      change ℝ ∙ a x = _
      apply Submodule.eq_of_le_of_finrank_le
      · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
        exact Submodule.mem_span_singleton.mpr ⟨r,f.symm⟩
      rw [finrank_span_singleton (left_ne h.ne),finrank_span_singleton
        ((map_ne_zero_iff a a.injective).mpr (left_ne h.ne))]
    · exact (no a ma r s k.1 k.2).elim

end QINilpotent.PaperII.Pairs
