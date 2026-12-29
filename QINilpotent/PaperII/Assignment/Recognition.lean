module

public import QINilpotent.PaperII.Assignment.Intersection

/-! Paper II §5, recognising a coset assignment. The family of candidates
may overlap. The conclusion is stated on the source, the test on the target. -/
@[expose] public section
namespace QINilpotent.PaperII.Assignment
open Module Filter Topology Set Metric MeasureTheory Measure NNReal
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    {E R : Submodule ℝ V}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {S : G → Prop} {B : G ≃ G} {K J : ℝ≥0}
    {s : Set (Submodule ℝ V)}

def assigned (P : Horizontal e D V) (B : G ≃ G) (E R : Submodule ℝ V) (y : G) : Prop :=
  ∃ a : V ≃ₗ[ℝ] V, blockAt P B (B.symm y) a.toLinearMap ∧ R.map a.toLinearMap = E

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem assigned.inverse (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    {P : Horizontal e D V} {y : G} (h : assigned P B E R y) :
    ∃ a : V ≃ₗ[ℝ] V, blockAt P B.symm y a.toLinearMap ∧ E.map a.toLinearMap = R := by
  obtain ⟨a,ha,hr⟩ := h
  exact ⟨a.symm,by simpa using ha.symm hf hi,map_back hr⟩

def constantAssignment (P : Horizontal e D V) (μ : Measure G) (B : G ≃ G)
    (R E : Submodule ℝ V) : Prop :=
  ∀ᵐ x ∂μ, ∀ b, blockAt P B x b → R.map b = E

theorem recognise (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (fin : s.Finite)
    (cover : ∀ a ∈ fullGroup H.horizontal, ∃ R ∈ s, R.map a.toLinearMap = E)
    (inv : ∀ R ∈ s, invariantAlong H.horizontal μ E (assigned H.horizontal B E R)) :
    ∃ R ∈ s, constantAssignment H.horizontal μ B R E := by
  have : ConnectedSpace G := e.exp.surjective.connectedSpace e.exp.continuous
  have ha : ∀ᵐ y ∂μ, ∃ R ∈ s, assigned H.horizontal B E R y := by
    filter_upwards [(inverse_quasi D μ hf hi).ae (H.ae_block μ hf)] with y hy
    obtain ⟨b,hb⟩ := hy
    let a := LinearEquiv.ofBijective b (H.block_equiv hf hi hb).1
    obtain ⟨R,hr,h⟩ := cover a (blockAt.mem_fullGroup (a := a) hb hf hi)
    exact ⟨R,hr,a,hb,h⟩
  have unique : ∀ R ∈ s, ∀ W ∈ s, ∀ y ∈ essential μ (assigned H.horizontal B E R),
      y ∈ essential μ (assigned H.horizontal B E W) → R = W := by
    intro R hr W hw y h k
    have reg (U : Submodule ℝ V) := Eventually.of_forall (f := ae μ)
      (fun z => fun hz : assigned H.horizontal B E U z => hz.inverse hf hi)
    exact le_antisymm (compare H hi hf (inv _ hr) (reg R) (inv _ hw) (reg W) h k)
      (compare H hi hf (inv _ hw) (reg W) (inv _ hr) (reg R) k h)
  obtain ⟨R,hr,h⟩ := single_event fin ha unique
  refine ⟨R,hr,?_⟩
  filter_upwards [(inverse_quasi D μ (B := B.symm) hi hf).ae h] with x hx
  obtain ⟨a,ha,hr'⟩ := hx
  rw [Equiv.symm_symm,B.symm_apply_apply] at ha
  intro b hb
  rwa [hb.unique ha]

theorem constantAssignment.fixed (hf : LipschitzWith K B)
    (ess : essentialBlock H.horizontal μ B LinearMap.id)
    (h : constantAssignment H.horizontal μ B R E) : R = E := by
  have sub : R.map (LinearMap.id : V →ₗ[ℝ] V) ≤ E :=
    ess.mapsTo (h.mono fun _ hx b hb => (hx b hb).le)
  rw [Submodule.map_id] at sub
  obtain ⟨x,hx,b,hb⟩ := (h.and (H.ae_block μ hf)).exists
  apply Submodule.eq_of_le_of_finrank_le sub
  rw [← hx b hb]
  exact Submodule.finrank_map_le _ _

theorem constantAssignment.trivial (h : constantAssignment H.horizontal μ B R E)
    (n : Normalised H.horizontal μ B) (irr : irreducibleBlocks H.horizontal μ B) :
    E = ⊥ ∨ E = ⊤ := by
  obtain ⟨_,hf,_⟩ := n.bilip
  rw [h.fixed H hf n.essential] at h
  exact irr E h

end QINilpotent.PaperII.Assignment
