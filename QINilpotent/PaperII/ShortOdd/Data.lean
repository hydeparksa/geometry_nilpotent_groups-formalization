module

public import QINilpotent.PaperII.ShortQuadratic.Theorem
public import QINilpotent.PaperII.Binary.Positive

/-! Parametrising the lowering space for the reduced one-node diagram. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering RankOne
open WallVolume WallSpectrum

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {a₁ : U} {q : ℕ}


theorem reduced_positive (p : Chamber M Y) (s : nodes M Y = {α}) (r : Strings.Reduced M α) :
    Span.positive M Y = {α} := by
  ext β
  constructor
  · intro b
    rw [Set.mem_singleton_iff]
    exact (single_or_double p s b).resolve_right (fun g => r (g ▸ b.2))
  · intro b
    have t : β ∈ nodes M Y := s.symm ▸ b
    exact t.1

theorem reduced_data (p : Chamber M Y) (s : nodes M Y = {α}) (r : Strings.Reduced M α) :
    Nonempty (Data M Y α (EuclideanSpace ℝ (Fin (finrank ℝ (rootSpace M T (-α)))))) :=
  RankOne.data p (reduced_positive p s r) r

end QINilpotent.PaperII.Short
