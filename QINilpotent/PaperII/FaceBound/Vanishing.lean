module

public import QINilpotent.PaperII.FaceBound.Profile

/-! Consequences of the comparison at degrees two and three. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule
open Serre.Symmetriser

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {b : ℕ} {C : Chain L n} {N : Submodule ℝ L}
    {ι : Type*} [DecidableEq ι] [Fintype ι] {d : Listing (fullGroup H.horizontal) Y μ ι}
    {a₀ : Option ι → ℤ} {m : Model H W}
namespace Spectrum
variable (s₀ : Spectrum d m) (t₀ : Trial μ (d.root d.first) (Set.range d.root) ξ)
include s₀ t₀

theorem vanish_two (w : ∀ j, d.scale j ≤ d.scale none) : Path.Commutes e i d.face := by
  apply s₀.commute (d.comparison t₀) (r := 2 * d.scale none)
    (fun j => mul_le_mul_of_nonneg_left (w j) two_pos.le)
  rw [d.extra t₀,mul_one]
  linarith [d.scale_pos none]

theorem vanish_three (w : ∀ j, d.scale j ≤ 2 * d.scale none) :
    stratum e (i.comp d.face.subtype) 2 = ⊥ := by
  apply s₀.vanish (d.comparison t₀) (r := 2 * (2 * d.scale none))
    (fun j => mul_le_mul_of_nonneg_left (w j) two_pos.le)
  rw [d.extra t₀,mul_one]
  push_cast
  linarith [d.scale_pos none]

theorem sharp_two (w : ∀ j, d.scale j ≤ 2 * d.scale none)
    (a : a₀ none = 2) (l : s₀.space a₀ ≠ ⊥) :
    finrank ℝ (s₀.space a₀) = 1 ∧
    ∀ j k, d.matrix.bond j k ≠ 0 →
      (a₀ j : ℝ) / d.profile ξ j = (a₀ k : ℝ) / d.profile ξ k :=
  (s₀.equality (d.comparison t₀) (r := 2 * (2 * d.scale none))
    (fun j => mul_le_mul_of_nonneg_left (w j) two_pos.le)
    (by rw [a,d.extra t₀]; push_cast; ring) l).2

end Spectrum

end QINilpotent.PaperII.Higher
