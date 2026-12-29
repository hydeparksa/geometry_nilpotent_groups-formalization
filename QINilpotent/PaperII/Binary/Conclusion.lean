module

public import QINilpotent.PaperII.Binary.Positive

/-! Paper II, Proposition split:one. Affinity with a single reduced positive root. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume
open scoped Submodule

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}
    {C : Chain L n} {l m : ℕ} {a₁ a₂ a₃ : U}
    {I : Type*} [Fintype I] {b : OrthonormalBasis I ℝ U}
    {F₁ F₂ F₃ : U →ₗ[ℝ] L} {z₁ z₂ z₃ : L} {ξ η ζ : L →L[ℝ] ℝ}

open MeasureTheory Measure
variable [FiniteDimensional ℝ U] [MeasurableSpace G] [BorelSpace G] (vol : Measure G)
    [IsHaarMeasure vol] [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]

namespace Data
variable (d : Data (fullGroup H.horizontal) Y α U)
    (h : Summit (fullGroup H.horizontal) Y μ x)

include d h vol

theorem split_one (hi : Adapted.Irreducible (fullGroup H.horizontal))
    (nz : ∃ a b c, H.tensor.T a b c ≠ 0) : globalAffinity D := by
  rcases (Nat.succ_le_of_lt d.parameter_pos).eq_or_lt with p|p
  · exact global_of_tests vol d.polar hi nz (.inr (d.binary_test h p.symm
      (first_zero H hi nz) nz))
  obtain ⟨q,w⟩ := h.mark d.pos
  have t := d.mark_positive h
  have a : 0 < q := by rw [w] at t; exact_mod_cast t
  have b := d.mark_even h w p
  rw [Nat.even_iff] at b
  by_cases r : 4 < q
  · exact d.split_enlarged vol h hi nz (by rw [w]; exact_mod_cast r) p
  rcases (show q = 2 ∨ q = 4 by omega) with z|z
  · exact d.split_q2 h vol hi nz (by simp [w,z])
  by_cases u : positiveTest H (fullGroup H.horizontal)
  · exact global_of_tests vol d.polar hi nz (.inr u)
  have f : μ (coroot α) = 4 := by simp [w,z]
  exact global_of_tests vol d.polar hi nz (.inr
    (d.quartic_test h f (d.column_one_zero h (by linarith) u) nz))

end Data

end QINilpotent.PaperII.RankOne
