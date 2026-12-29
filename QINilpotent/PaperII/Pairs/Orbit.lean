module

public import QINilpotent.PaperII.Pairs.Generic

/-! An orbit of a sum of horizontal lines is finite. If a
block moves the sum, at least one of its lines is sent outside. -/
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
theorem finite_orbit (l : CompactCase.Lines H T) (sub : S ⊆ hWeights T) :
    ∃ s : Set (Submodule ℝ V), s.Finite ∧
      ∀ a ∈ fullGroup H.horizontal, (faceSpace S).map a.toLinearMap ∈ s := by
  refine ⟨sSup '' 𝒫 (spaces T),l.centre.finite.powerset.image _,?_⟩
  intro a ha
  unfold faceSpace
  rw [Submodule.map_iSup]
  refine ⟨Set.range (fun μ : S => (hSpace T μ.val).map a.toLinearMap),?_,sSup_range⟩
  rintro _ ⟨μ,rfl⟩
  exact l.centre.permutes (sub μ.property) a ha

omit [FiniteDimensional ℝ L] in
theorem moved (ne : (faceSpace S).map a.toLinearMap ≠ faceSpace S) :
    ∃ α ∈ S, ∃ x ∈ hSpace T α, a x ∉ faceSpace S := by
  by_contra! h
  apply ne
  have m : (faceSpace S).map a.toLinearMap ≤ faceSpace S := by
    refine Submodule.map_le_iff_le_comap.mpr (face_le ?_)
    exact fun α ha _ hx => h _ ha _ hx
  refine Submodule.eq_of_le_of_finrank_le m ?_
  have t := Submodule.finrank_map_le a.symm.toLinearMap ((faceSpace S).map a.toLinearMap)
  rwa [Assignment.map_back (a := a) (E := faceSpace S) rfl] at t

theorem image_weight (l : CompactCase.Lines H T) (m : a ∈ fullGroup H.horizontal)
    (hx : x ∈ hSpace T α) (n : x ≠ 0) : ∃ γ : T →ₗ[ℝ] ℝ, a x ∈ hSpace T γ := by
  obtain ⟨γ,_,eq⟩ := l.centre.permutes (mem_weights.mpr ⟨x,hx,n⟩) a m
  exact ⟨γ,eq.symm ▸ (show a x ∈ (hSpace T α).map a.toLinearMap from ⟨x,hx,rfl⟩)⟩

variable [MeasurableSpace G] [BorelSpace G] {μ : MeasureTheory.Measure G}
    [MeasureTheory.Measure.IsHaarMeasure μ] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [SecondCountableTopology G] {B : G ≃ G}

theorem force (l : CompactCase.Lines H T) (sub : S ⊆ hWeights T) (ne : S.Nonempty)
    {P Q : Submodule ℝ L} (d : FlagVolume.Splitting H (faceSpace S) P Q)
    (norm : Normalised H.horizontal μ B) (irr : irreducibleBlocks H.horizontal μ B) :
    faceSpace S = ⊤ := by
  obtain ⟨s,fin,p⟩ := finite_orbit l sub
  obtain ⟨α,h⟩ := ne
  refine d.trivial ?_ fin p norm irr
  intro z
  exact (show hSpace T α ≠ ⊥ from sub h) (bot_unique ((in_face h).trans z.le))

end QINilpotent.PaperII.Pairs
