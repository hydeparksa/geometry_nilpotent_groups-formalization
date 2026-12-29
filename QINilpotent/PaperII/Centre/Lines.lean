module

public import QINilpotent.PaperII.Centre.Projection

/-! In the normalised minimal example the symmetric centre acts by scalars,
or else all its joint eigenspaces are lines. -/
@[expose] public section
namespace QINilpotent.PaperII.Centre
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {T : Submodule ℝ (V →L[ℝ] V)} {α β : T →ₗ[ℝ] ℝ}
    [MeasurableSpace G] [BorelSpace G] {μ : MeasureTheory.Measure G}
    [MeasureTheory.Measure.IsHaarMeasure μ] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [SecondCountableTopology G] {B : G ≃ G}

theorem SymmetricCentre.lines (z : SymmetricCentre (fullGroup H.horizontal) T)
    (norm : Normalised H.horizontal μ B) (irr : irreducibleBlocks H.horizontal μ B)
    (multi : (hWeights T).Nontrivial) (u : α ∈ hWeights T) : finrank ℝ (hSpace T α) = 1 := by
  obtain ⟨_,hf,hi⟩ := norm.bilip
  have full : Adapted.Irreducible (fullGroup H.horizontal) := irr.full H hf hi
  obtain ⟨R,r⟩ := z.coordinate full u
  obtain ⟨β,v,n⟩ := multi.exists_ne α
  apply le_antisymm _ (Submodule.one_le_finrank_iff.mpr u)
  by_contra! h
  exact space_proper v n.symm (r.trivial z.finite (z.permutes u) h norm irr)

theorem SymmetricCentre.scalar_or_lines (z : SymmetricCentre (fullGroup H.horizontal) T)
    (norm : Normalised H.horizontal μ B) (irr : irreducibleBlocks H.horizontal μ B) :
    (∀ X ∈ T, ∃ r : ℝ, X = r • 1) ∨
    ((hWeights T).Nontrivial ∧ ∀ α ∈ hWeights T, finrank ℝ (hSpace T α) = 1) := by
  by_cases h : (hWeights T).Nontrivial
  · exact Or.inr ⟨h,fun _ => z.lines norm irr h⟩
  left
  intro X hx
  obtain ⟨r,eq⟩ : ∃ r : ℝ, ∀ α ∈ hWeights T, α ⟨X,hx⟩ = r := by
    by_cases ne : (hWeights T).Nonempty
    · obtain ⟨α,u⟩ := ne
      exact ⟨α ⟨X,hx⟩,fun β v => congrArg (· ⟨X,hx⟩) (not_nontrivial_iff.mp h v u)⟩
    exact ⟨0,fun α v => (ne ⟨α,v⟩).elim⟩
  refine ⟨r,?_⟩
  ext x
  change X x = r • x
  induction x using z.commuting.weight_induction with
  | zero => rw [map_zero,smul_zero]
  | add y w a b => rw [map_add,a,b,smul_add]
  | mem β y hy =>
    by_cases n : y = 0
    · rw [n,map_zero,smul_zero]
    have k := mem_hSpace.mp hy ⟨X,hx⟩
    rw [eq β (mem_weights.mpr ⟨y,hy,n⟩)] at k
    exact k

end QINilpotent.PaperII.Centre
