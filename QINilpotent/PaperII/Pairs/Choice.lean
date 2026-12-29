module

public import QINilpotent.PaperII.Pairs.Action

/-! Keep a union of entire pairs of a given sum. The unused
neutral horizontal vectors and the unused brackets must lie in U. -/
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

structure Choice (e : ExpChart G L) (i : V →ₗ[ℝ] L) (σ : T →ₗ[ℝ] ℝ)
    (Y : T) (S : Set (T →ₗ[ℝ] ℝ)) (U : Submodule ℝ L) : Prop where
  sep : Separating e i σ Y
  paired : ∀ α ∈ S, ∃ β ∈ S, Edge e i α β ∧ α + β = σ
  zero : ∀ α ∈ S, α Y = 0
  unused : ∀ ⦃α⦄, α ∈ hWeights T → α Y = 0 → α ∉ S → ∀ ⦃x⦄, x ∈ hSpace T α → i x ∈ U
  other : ∀ ⦃α β : T →ₗ[ℝ] ℝ⦄, α + β = σ → α ∉ S →
    ∀ ⦃x⦄, x ∈ hSpace T α → ∀ ⦃y⦄, y ∈ hSpace T β → e.ad (i x) (i y) ∈ U

omit [FiniteDimensional ℝ V]
section
omit [FiniteDimensional ℝ L]

theorem Choice.sub (p : Choice e i σ Y S U) : S ⊆ hWeights T := by
  intro α h
  obtain ⟨_,_,e,_⟩ := p.paired _ h
  exact e.left

theorem Choice.partner (p : Choice e i σ Y S U) (h : α ∈ S) (eq : α + β = σ) : β ∈ S := by
  obtain ⟨γ,hg,_,k⟩ := p.paired _ h
  exact add_left_cancel (k.trans eq.symm) ▸ hg

end

theorem Choice.rejected (p : Choice e i σ Y S U) (t : Acts H Y A)
    (hx : x ∈ hSpace T α) (hy : y ∈ hSpace T β) (n : α ∉ S) :
    e.ad (i x) (i y) ∈ Cut.right A U := by
  by_cases z : e.ad (i x) (i y) = 0
  · rw [z]; exact Submodule.zero_mem _
  by_cases eq : α+β = σ
  · exact Submodule.mem_sup_right (p.other eq n hx hy)
  have neg := p.sep.neg _ ⟨α,β,⟨x,hx,y,hy,z⟩,rfl⟩ eq
  exact Submodule.mem_sup_left (Cut.in_band (S := Iio 0) neg (t.bracket hx hy))

end QINilpotent.PaperII.Pairs
