module

public import QINilpotent.PaperII.Pairs.Orbit

/-! Exponentiate a central direction and read the sign of
each horizontal weight and bracket weight on the resulting
automorphism of the full algebra. -/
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

structure Acts (H : Stratified e D i c) (Y : T) (A : L →L[ℝ] L) : Prop where
  realised : ∃ a, Realises H a A
  horizontal : ∀ ⦃α : T →ₗ[ℝ] ℝ⦄, ∀ ⦃x⦄, x ∈ hSpace T α → i x ∈ Cut.eig A (α Y)

theorem flow_exists (l : CompactCase.Lines H T) (Y : T) :
    ∃ a ∈ fullGroup H.horizontal, ∀ ⦃α : T →ₗ[ℝ] ℝ⦄, ∀ ⦃x⦄, x ∈ hSpace T α →
      a x = Real.exp (α Y) • x := by
  obtain ⟨a,m,ha⟩ := l.centre.closed.line (l.centre.commuting.le Y.property) 1
  refine ⟨a,m,?_⟩
  intro α x h
  change operator a x = _
  rw [ha,flow_eigen (mem_hSpace.mp h Y) 1,one_mul]

theorem acts (l : CompactCase.Lines H T) (Y : T) : ∃ A, Acts H Y A := by
  obtain ⟨a,m,f⟩ := flow_exists l Y
  obtain ⟨A,t⟩ := realisation (H := H) m
  refine ⟨A,⟨a,t⟩,?_⟩
  intro α x h
  rw [Cut.mem_eig,show A (i x) = i (a x) from (lifts t).first x,f h,map_smul]

omit [FiniteDimensional ℝ V]

theorem Acts.bracket (t : Acts H Y A) (hx : x ∈ hSpace T α) (hy : y ∈ hSpace T β) :
    e.ad (i x) (i y) ∈ Cut.eig A ((α+β) Y) := by
  obtain ⟨a,m⟩ := t.realised
  exact Cut.ad_eig m (t.horizontal hx) (t.horizontal hy)

theorem Acts.fix (t : Acts H Y A) (f : ∀ γ ∈ S, γ Y = 0)
    (hx : x ∈ faceSpace S) : A (i x) = i x := by
  refine face_induction (motive := fun v => A (i v) = i v) hx ?_ (by simp) ?_
  · intro γ h y hy
    exact Cut.fixed.mp (by rw [← f γ h]; exact t.horizontal hy)
  · intro y z hy hz; rw [map_add,map_add,hy,hz]

end QINilpotent.PaperII.Pairs
