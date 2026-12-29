module

public import QINilpotent.PaperII.Pairs.Choice

/-! The chosen and unused vectors cover the first two layers.
Non-neutral vectors are allocated by the sign of their weight. -/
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

theorem Choice.horizontal (p : Choice e i σ Y S U) (l : CompactCase.Lines H T)
    (t : Acts H Y A) (M : Submodule ℝ L) (v : V) :
    i v ∈ Cut.combined H A (faceSpace S) M U := by
  induction v using l.centre.commuting.weight_induction with
  | zero => simp
  | add y z h k => rw [map_add]; exact Submodule.add_mem _ h k
  | mem α x hx =>
    by_cases ne : α Y = 0
    · by_cases s : α ∈ S
      · have f := in_face s hx
        exact Submodule.mem_sup_left (Cut.left_first (t.fix p.zero f) f)
      by_cases z : x = 0
      · simp [z]
      exact Submodule.mem_sup_right (Submodule.mem_sup_right
        (p.unused (mem_weights.mpr ⟨_,hx,z⟩) ne s hx))
    exact Cut.nonzero (t.horizontal hx) ne

omit [FiniteDimensional ℝ V] in
theorem chosen_left (d : Cut.Selection H A E M U) (hx : x ∈ E) (hy : y ∈ E)
    (m : Realises H a A) : e.ad (i x) (i y) ∈ Cut.left H A E M := by
  apply Cut.left_second _ (d.sub _ hx _ hy) (mem_next_stratum x (mem_first_stratum _ _ y))
  rw [Cut.fixed,Homology.bracket m,d.fix _ hx,d.fix _ hy]

theorem Choice.second (p : Choice e i σ Y S U) (l : CompactCase.Lines H T)
    (t : Acts H Y A) (d : Cut.Selection H A (faceSpace S) M U) (v w : V) :
    e.ad (i v) (i w) ∈ Cut.combined H A (faceSpace S) M U := by
  obtain ⟨a,m⟩ := t.realised
  refine brackets l ?_ v w
  intro α β x hx y hy n
  by_cases eq : α+β = σ
  · by_cases s : α ∈ S
    · exact Submodule.mem_sup_left (chosen_left d (in_face s hx) (in_face (p.partner s eq) hy) m)
    exact Submodule.mem_sup_right (p.rejected t hx hy s)
  exact Cut.nonzero (t.bracket hx hy)
    (p.sep.neg _ ⟨_,_,⟨x,hx,y,hy,n⟩,rfl⟩ eq).ne

end QINilpotent.PaperII.Pairs
