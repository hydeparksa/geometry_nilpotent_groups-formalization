module

public import QINilpotent.PaperII.SymbolTestRigidity.Irreducible

/-! The cohomological character test. The complex invariant subspace can have arbitrary multiplicities and need not be defined over the reals. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {u' v' : M} {w : M →ₗ[ℝ] ℂ} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}
open MeasureTheory Measure NNReal FiniteType
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {J K : ℝ≥0} {F : G ≃ G}
    {f : Frame H Y μ} {τ η : Form L (n+1)}
    {R : Cohomology H n q M} {P : Gauge H n} {d : Line Y μ}
    {p : Paired f vol F q τ η}
open Detection Stratified

theorem impossible (g : Generated (fullGroup H.horizontal) Y μ) (d : Line Y μ)
    (N : Normalised H.horizontal vol F) (stable : R.Stable S) (mv : Moves R.ρ S)
    (test : R.Criterion d S) : False := by
  have inv : Invariant R.ρ (kernel S) := by
    intro A m x b w l
    exact b _ (stable m l)
  have st := inv.orthogonal g.polar
  let T := active R.ρ (kernel S)ᗮ
  have t : Moments.NoRankOne (centreMaps T).subtype :=
    no_rank (active_perfect g.closed g.polar st) fun _ =>
      common_kernel (irreducible g d) (active_ne g.closed g.polar inv mv) (active_conj g.closed st)
  obtain ⟨_,hf,hi⟩ := N.bilip
  have hb := Energy.full_blocks H vol hf hi
  have z : ∀ᵐ x ∂vol, (Energy.gradient H F x).toLinearMap ∈ centreMaps T := by
    filter_upwards [hb,ae_essential H.horizontal vol F] with x a y
    obtain ⟨b,r,h⟩ := a
    have m := y _ h
    have op := mem_operators.mpr r
    have f (v) (l : v ∈ (kernel S)ᗮ) : R.ρ.act (operator b) v = v := by
      have j : R.ρ.act (operator b) v - v ∈ kernel S := by
        intro w e
        rw [map_sub,Cohomology.fixes g d N stable test r m e,sub_self]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp
        ((kernel S)ᗮ.sub_mem (st op _ l) l) _ j))
    rw [Energy.gradient,block_operator H hf h]
    exact ⟨_,(centraliser T).sub_mem (centralises g.closed g.polar st r f)
      (centraliser_one T),rfl⟩
  obtain ⟨x,u⟩ := N.moved
  refine u (identity_of_polynomial H.triangular hf hi N.one H.generates
    (μ := vol) ?_ N.attained (LinearLaw.rays hf t z) x)
  filter_upwards [hb] with y h
  obtain ⟨a,_,s⟩ := h
  exact ⟨_,s⟩

omit [BorelSpace G] [MeasurableSpace G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem sym_loss (g : Generated (fullGroup H.horizontal) Y μ) (d : Line Y μ)
    (stable : R.Stable S) (mv : Moves R.ρ S) (test : R.Criterion d S) :
    globalAffinity D := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology G := e.exp.symm.secondCountableTopology
  apply H.global_iff.mpr
  by_contra v
  obtain ⟨_,N⟩ := H.exists_normalised haar v
  exact impossible g d N stable mv test

omit [BorelSpace G] [MeasurableSpace G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem sym_cup (g : Generated (fullGroup H.horizontal) Y μ) (d : Line Y μ)
    (stable : R.Stable S) (mv : Moves R.ρ S)
    (test : ∀ ⦃δ w⦄, w ∈ S → R.Highest Y μ δ w → R.Multiplied d δ w) :
    globalAffinity D :=
  sym_loss g d stable mv fun _ _ m h => Or.inr (test m h)

omit [BorelSpace G] [MeasurableSpace G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem sym_restriction (g : Generated (fullGroup H.horizontal) Y μ) (d : Line Y μ)
    (stable : R.Stable S) (mv : Moves R.ρ S)
    (test : ∀ ⦃δ w⦄, w ∈ S → R.Highest Y μ δ w →
      NoHigher H Y μ n q δ ∧ R.Restricted d δ w) :
    globalAffinity D :=
  sym_loss g d stable mv fun _ _ m h => Or.inl (test m h)

end SymbolTest

end QINilpotent.PaperII
