module

public import QINilpotent.PaperII.WallSpectrum.Weights

/-! The neutral formula on the wall and positivity of the maximum. -/
@[expose] public section
namespace QINilpotent.PaperII.WallSpectrum
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}

noncomputable abbrev positivePart (H : Stratified e D i c) (μ α : T →ₗ[ℝ] ℝ) (θ : ℝ) :=
  positiveSpace (step H μ α θ) (wall e i μ α)

noncomputable abbrev zeroPart (H : Stratified e D i c) (μ α : T →ₗ[ℝ] ℝ) (θ : ℝ) :=
  neutralSpace (step H μ α θ) (wall e i μ α)

abbrev Frame (H : Stratified e D i c) (μ α : T →ₗ[ℝ] ℝ) (θ : ℝ)
    (p : Fin s → L) (w : Fin s → ℝ) :=
  Resolution e (step H μ α θ) (wall e i μ α) (zeroPart H μ α θ) p w

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem wall_stable (H : Stratified e D i c) (μ α : T →ₗ[ℝ] ℝ) :
    FlagVolume.Stable e (wall e i μ α) :=
  fun _ hx _ hy => closed_algebraSpan H.smooth hx hy

namespace Setting
variable (d : Setting H Y μ α θ)
include d

theorem resolve :
    let P := positivePart H μ α θ
    ∃ (b : Basis (Fin (finrank ℝ P)) ℝ P) (w : Fin (finrank ℝ P) → ℝ),
      Frame H μ α θ (P.subtype ∘ b) w := by
  obtain ⟨a,ma⟩ := d.realises
  exact Neutral.resolve ma d.diagonal (wall_stable H μ α)

theorem maximum_pos (f : Frame H μ α θ p w) : 0 < ∑ j, w j := by
  obtain ⟨x,hx,nx⟩ := mem_weights.mp d.highest.occurs
  exact f.sum_spec (top_inside hx) (d.top hx) d.pos ((map_ne_zero_iff i H.injective).mpr nx)

theorem logarithm :
    ∃ U : End ℝ L, IsLog (step H μ α θ) (wall e i μ α) U ∧
      (∀ u ∈ wall e i μ α, ∀ v ∈ wall e i μ α, U (e.ad u v) = e.ad (U u) v + e.ad u (U v)) ∧
      ∀ n k u, WallWord e i μ α n k u → U u = (((n+1:ℕ):ℝ)*θ - (k:ℝ)) • u := by
  obtain ⟨a,ma⟩ := d.realises
  obtain ⟨U,hu⟩ := d.diagonal.logarithm
  exact ⟨U,hu,fun _ hx _ hy => hu.derivation ma d.diagonal (wall_stable H μ α) hx hy,
    fun _ _ _ h => hu h.inside (d.word h)⟩

end Setting

end QINilpotent.PaperII.WallSpectrum
