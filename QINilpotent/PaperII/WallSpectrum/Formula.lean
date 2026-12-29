module

public import QINilpotent.PaperII.WallSpectrum.Test

/-! The homology identity with the maximal eigenvalue expressed as the positive trace. -/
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

theorem Setting.formula (d : Setting H Y μ α θ) {U : End ℝ L}
    (l : IsLog (step H μ α θ) (wall e i μ α) U) :
    let P := positivePart H μ α θ
    let N := zeroPart H μ α θ
    ∃ (b : Basis (Fin (finrank ℝ P)) ℝ P) (w : Fin (finrank ℝ P) → ℝ)
      (hp : ∀ x ∈ P, U x ∈ P),
      Frame H μ α θ (P.subtype ∘ b) w ∧
      LinearMap.trace ℝ P (U.restrict hp) = ∑ j, w j ∧
      0 < LinearMap.trace ℝ P (U.restrict hp) ∧
      ∀ n : ℕ, Nonempty (homologyOn H N n ≃ₗ[ℝ] maxHomology H (wall e i μ α)
        (step H μ α θ) (LinearMap.trace ℝ P (U.restrict hp)) (n + finrank ℝ P)) := by
  intro P N
  obtain ⟨b,w,f⟩ := d.resolve
  obtain ⟨hp,eq⟩ := l.positive_trace (b := b) f.positive inf_le_left
  refine ⟨b,w,hp,f,eq,?_,?_⟩
  · rw [eq]
    exact d.maximum_pos f
  · intro n
    rw [eq]
    exact ⟨f.homology H n⟩

end QINilpotent.PaperII.WallSpectrum
