module

public import QINilpotent.PaperII.SymbolComplexRigidity.Fixed
public import QINilpotent.PaperII.Minimal.Example

/-! Paper II §20, the cohomological loss test over the complex numbers. Cartan weights are expressed on chains paired with the cohomology classes. Reversing the axes gives the inverse pullback convention. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k r q : ℕ}
    {x y : L} {u v : V} {C : Chain L n} {B : Chain L (n+1)}
    {A : L →L[ℝ] L} {X Y : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}
variable {S : Submodule ℂ (M →ₗ[ℝ] ℂ)} {P : Gauge H n} {l : Dual ℂ (Vec M)}
variable {T : Submodule ℝ (V →L[ℝ] V)} {Y₀ : T} {μ₀ : T →ₗ[ℝ] ℝ}
    {f : SymbolTest.Frame H Y₀ μ₀} {b : Dual ℂ (Vec (Chain L (n+1)))} {w : M →ₗ[ℝ] ℂ}
open MeasureTheory Measure NNReal FiniteType
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {F : G ≃ G} {τ η : Form L (n+1)}
open Detection Stratified

theorem impossible (a : Absolute H) (h : K.Highest μ ρ) (pol : PolarGroup (fullGroup H.horizontal))
    (N : Normalised H.horizontal vol F) (stable : R.Stable S) (mv : MovesC R S)
    (test : Criterion K μ ρ R S) : False := by
  have inv : Invariant R.ρ (kernel S) := by
    intro A m x b w l
    exact b _ (stable m l)
  have st := inv.orthogonal pol
  let T := active R.ρ (kernel S)ᗮ
  have cl := closed_full H
  have t : Moments.NoRankOne (centreMaps T).subtype :=
    no_rank (active_perfect cl pol st) fun _ =>
      common_kernel a.irreducible (active_ne cl pol inv (moves_iff.mp mv)) (active_conj cl st)
  obtain ⟨_,hf,hi⟩ := N.bilip
  have hb := Energy.full_blocks H vol hf hi
  have z : ∀ᵐ x ∂vol, (Energy.gradient H F x).toLinearMap ∈ centreMaps T := by
    filter_upwards [hb,ae_essential H.horizontal vol F] with x u y
    obtain ⟨b,r,h₀⟩ := u
    have m := y _ h₀
    have op := mem_operators.mpr r
    have f (v) (l : v ∈ (kernel S)ᗮ) : R.ρ.act (operator b) v = v := by
      have j : R.ρ.act (operator b) v - v ∈ kernel S := by
        intro w e
        rw [map_sub,fixes a h pol N stable test r m e,sub_self]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp
        ((kernel S)ᗮ.sub_mem (st op _ l) l) _ j))
    rw [Energy.gradient,block_operator H hf h₀]
    exact ⟨_,(centraliser T).sub_mem (centralises cl pol st r f) (centraliser_one T),rfl⟩
  obtain ⟨x,u⟩ := N.moved
  refine u (identity_of_polynomial H.triangular hf hi N.one H.generates
    (μ := vol) ?_ N.attained (LinearLaw.rays hf t z) x)
  filter_upwards [hb] with y h
  obtain ⟨a,_,s⟩ := h
  exact ⟨_,s⟩

omit [BorelSpace G] [MeasurableSpace G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem sym_loss (tr : TransposeStable H) (a : Absolute H) (h : K.Highest μ ρ)
    (stable : R.Stable S) (mv : MovesC R S) (test : Criterion K μ ρ R S) :
    globalAffinity D := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology G := e.exp.symm.secondCountableTopology
  apply H.global_iff.mpr
  by_contra v
  obtain ⟨_,N⟩ := H.exists_normalised haar v
  exact impossible a h tr.polar N stable mv test

omit [BorelSpace G] [MeasurableSpace G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem sym_cup (tr : TransposeStable H) (a : Absolute H) (h : K.Highest μ ρ)
    (stable : R.Stable S) (mv : MovesC R S)
    (test : ∀ ⦃θ l⦄, row l ∈ S → K.High R θ l → Multiplied R ρ l) :
    globalAffinity D :=
  sym_loss tr a h stable mv fun _ _ m u => Or.inr (test m u)

omit [BorelSpace G] [MeasurableSpace G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem sym_restriction (tr : TransposeStable H) (a : Absolute H) (h : K.Highest μ ρ)
    (stable : R.Stable S) (mv : MovesC R S)
    (test : ∀ ⦃θ l⦄, row l ∈ S → K.High R θ l →
      NoHigherC K μ n q (q • μ - θ) ∧ Restricted R ρ l) :
    globalAffinity D :=
  sym_loss tr a h stable mv fun _ _ m u => Or.inl (test m u)

end SymbolComplex

end QINilpotent.PaperII
