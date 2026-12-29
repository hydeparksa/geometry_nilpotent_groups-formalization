module

public import QINilpotent.PaperII.Minimal.Affinity

/-! Selection of the least horizontal rank. All groups in the
comparison have the same upper step bound. A nonzero third layer
is required, even when the upper bound is larger than three. -/
@[expose] public section
namespace QINilpotent.PaperII
open MeasureTheory Measure NNReal Module TopologicalSpace

universe u v w

structure MinimalCase (c : ℕ) where
  G : Type u
  L : Type v
  V : Type w
  [group : Group G]
  [metric : MetricSpace G]
  [topGroup : IsTopologicalGroup G]
  [isometric : IsIsometricSMul G G]
  [normL : NormedAddCommGroup L]
  [spaceL : NormedSpace ℝ L]
  [finiteL : FiniteDimensional ℝ L]
  [normV : NormedAddCommGroup V]
  [spaceV : NormedSpace ℝ V]
  [finiteV : FiniteDimensional ℝ V]
  e : ExpChart G L
  D : Dilations G
  i : V →ₗ[ℝ] L
  H : Stratified e D i c
  lower : smallerRank.{u,v,w} c (finrank ℝ V)
  first : H.tensor.first = ⊥
  third : ∃ x y z, H.tensor.T x y z ≠ 0
  [meas : MeasurableSpace G]
  [borel : BorelSpace G]
  μ : Measure G
  [haar : IsHaarMeasure μ]
  B : G ≃ G
  normal : Normalised H.horizontal μ B
  irreducible : irreducibleBlocks H.horizontal μ B

attribute [instance] MinimalCase.group MinimalCase.metric MinimalCase.topGroup
  MinimalCase.isometric MinimalCase.normL MinimalCase.spaceL MinimalCase.finiteL
  MinimalCase.normV MinimalCase.spaceV MinimalCase.finiteV MinimalCase.meas
  MinimalCase.borel MinimalCase.haar

variable {c : ℕ}

instance MinimalCase.locallyCompact (M : MinimalCase c) : LocallyCompactSpace M.G :=
  M.e.exp.symm.isClosedEmbedding.locallyCompactSpace

instance MinimalCase.countableTopology (M : MinimalCase c) : SecondCountableTopology M.G :=
  M.e.exp.symm.secondCountableTopology

theorem MinimalCase.full_irreducible (M : MinimalCase c) (E : Submodule ℝ M.V)
    (inv : ∀ a ∈ fullGroup M.H.horizontal, E.map a.toLinearMap = E) :
    E = ⊥ ∨ E = ⊤ := by
  obtain ⟨_,hf,hi⟩ := M.normal.bilip
  exact M.irreducible.full M.H hf hi E inv

theorem minimal_below {n : ℕ} (h : ¬smallerRank.{u,v,w} c n) :
    ∃ M : MinimalCase.{u,v,w} c, finrank ℝ M.V < n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    unfold smallerRank at h
    push Not at h
    obtain ⟨G,L,V,g,m,t,d,nl,sl,fl,nv,sv,fv,e,D,i,H,rank,hs,third,failure⟩ := h
    by_cases lower : smallerRank.{u,v,w} c (finrank ℝ V)
    · let : MeasurableSpace G := borel G
      let : BorelSpace G := ⟨rfl⟩
      have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
      have : SecondCountableTopology G := e.exp.symm.secondCountableTopology
      obtain ⟨B,hB,irr⟩ := H.minimal haar lower hs failure
      exact ⟨{ G := G, L := L, V := V, e := e, D := D, i := i, H := H, lower := lower,
               first := hs, third := third, μ := haar, B := B, normal := hB, irreducible := irr },rank⟩
    · obtain ⟨M,hM⟩ := ih _ rank lower
      exact ⟨M,hM.trans rank⟩

variable {G : Type u} {L : Type v} {V : Type w}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G}
    (H : Stratified e D i c)

theorem Stratified.minimal_of_failure (hs : H.tensor.first = ⊥) (bad : ¬globalAffinity D) :
    ∃ M : MinimalCase.{u,v,w} c, finrank ℝ M.V ≤ finrank ℝ V := by
  have third : ∃ x y z, H.tensor.T x y z ≠ 0 := by
    by_contra! h
    have hz (x : V) : x = 0 := by
      have mem := H.tensor.mem_first.mpr (h x)
      rwa [hs,Submodule.mem_bot] at mem
    apply bad
    exact H.global_iff.mpr fun _ _ _ _ _ => ⟨0,fun _ => (hz _).trans (hz _).symm⟩
  have failure : ¬smallerRank.{u,v,w} c (finrank ℝ V + 1) := fun smaller =>
    bad (H.global_iff.mpr (smaller H (Nat.lt_succ_self _) hs third))
  simpa only [Nat.lt_succ_iff] using minimal_below failure

end QINilpotent.PaperII
