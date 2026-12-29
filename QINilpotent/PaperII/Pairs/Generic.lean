module

public import QINilpotent.PaperII.Pairs.Dual

/-! A generic direction in the common kernel is non-zero on
all other weights. We use this only after all non-zero bracket
pairs have been shown to have the same sum. -/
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

theorem avoid (l : CompactCase.Lines H T) (h : Edge e i α β) :
    ∃ Z : T, α Z = 0 ∧ β Z = 0 ∧ ∀ γ ∈ hWeights T, γ ∉ ({α,β} : Set _) → γ Z ≠ 0 := by
  let K := LinearMap.ker α ⊓ LinearMap.ker β
  let r (γ : T →ₗ[ℝ] ℝ) := γ.comp K.subtype
  obtain ⟨Z,hz⟩ := generic_avoid (F := ↥K) (s := r '' hWeights T) (l.centre.commuting.finite_horizontal.image r)
  refine ⟨Z,Z.property.1,Z.property.2,?_⟩
  intro γ g n
  obtain ⟨X,p,q,z⟩ := third l h.left h.right (h.distinct l) g (fun t => n (Or.inl t))
    (fun t => n (Or.inr t))
  exact hz _ (mem_image_of_mem r g) (fun u =>
    z (LinearMap.congr_fun u (⟨X,p,q⟩ : K)))

end QINilpotent.PaperII.Pairs
