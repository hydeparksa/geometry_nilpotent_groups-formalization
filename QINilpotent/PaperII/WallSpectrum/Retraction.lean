module

public import QINilpotent.PaperII.WallSpectrum.Ray

/-! The exposed projection reflects boundaries of chains supported on the wall. -/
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

omit [FiniteDimensional ℝ L] in
theorem push_fixed {P : Submodule ℝ L} (a : ∀ u ∈ P, A u = u)
    {C : Chain L n} (hc : C ∈ part P n) : pushChain A n C = C := by
  refine part_ext (f := pushChain A n) (g := LinearMap.id) ?_ hc
  intro v hv
  rw [Euler.push_simple,show A ∘ v = v from funext fun j => a (v j) (hv j)]
  rfl

theorem Setting.survives (d : Setting H Y μ α θ) {C : Chain L n}
    (hc : C ∈ part (wall e i μ α) n) (hb : C ∉ boundsOn H (wall e i μ α) n) :
    C ∉ LinearMap.range (boundaryMap H n) := by
  obtain ⟨Z,hz⟩ := outside d.toChamber (singleton_subset_iff.mpr d.node)
  let E := piece μ {α}
  let P := extend H E.starProjection
  have l : Lift e i E.starProjection P.toLinearMap :=
    extend_lift H (projection_limit (d.exposes hz) d.torus.toCommuting)
  have f : ∀ u ∈ wall e i μ α, P u = u := fun _ h =>
    Retract.fixes l (E := E) (fun _ hx => Submodule.starProjection_eq_self_iff.mpr hx) h
  have m : Preserves e ⊤ P := ⟨l.bracket H,fun _ _ => trivial⟩
  rintro ⟨B,hB⟩
  apply hb
  refine ⟨pushChain P _ B,push_part (M := ⊤)
    (fun v _ => lands H l (Submodule.starProjection_apply_mem E) v) (by rw [part_top]; trivial),?_⟩
  rw [m.boundary H,hB,push_fixed f hc]

end QINilpotent.PaperII.WallSpectrum
