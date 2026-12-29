module

public import QINilpotent.PaperII.Path.Middle

/-! Differentiate the relation between a top vector and its
first lowering. The repeated lowering spans the bottom line. -/
@[expose] public section
namespace QINilpotent.PaperII.Path
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Edge

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β η δ γ : T →ₗ[ℝ] ℝ} {J I S R : Set (T →ₗ[ℝ] ℝ)}
    {x y z : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}

theorem Marked.bottom (p : Marked (fullGroup H.horizontal) Y μ α J η)
    (wall : Commutes e i (piece μ {α})) (m : x ∈ hSpace T μ) :
    hSpace T (Strings.mirror η μ) ≤ central e i x := by
  by_cases n : x = 0
  · intro y _
    change e.ad (i x) (i y) = 0
    simp [n]
  obtain ⟨X,u⟩ := unit_exists p.shape.root
  obtain ⟨_,_,v,k⟩ := p.string u m n
  rw [← p.mirror] at v
  have d := derivative (H := H) u.1.1 (p.middle wall m u)
  rw [ExpChart.ad_self H.smooth,zero_add] at d
  have t := (mirror_size p.toChamber p.shape.root μ).trans p.top_line
  rw [line_eq v k t]
  exact (Submodule.span_singleton_le_iff_mem _ _).mpr d

theorem Marked.commutes (p : Marked (fullGroup H.horizontal) Y μ α J η)
    (wall : Commutes e i (piece μ {α})) : Commutes e i (piece μ J) := by
  apply from_top p.toGenerated p.route.nodes
  intro x m
  refine p.piece_le p.route.nodes ?_
  intro ν y w
  by_cases n : y = 0
  · rw [n]; exact Submodule.zero_mem _
  rcases p.levels w n with h|h|h
  · exact p.middle_word wall m w (by linarith)
  · exact p.middle_word wall m w h.ge
  have b := w.weight
  rw [p.lower_weight (in_weights w n) h] at b
  exact p.bottom wall m b

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ L] in
theorem Commutes.proper (h : Commutes e i E) (nz : ∃ x y z, H.tensor.T x y z ≠ 0) : E ≠ ⊤ := by
  rintro rfl
  obtain ⟨x,y,z,t⟩ := nz
  apply t
  change e.ad (i x) (e.ad (i y) (i z)) = 0
  rw [h _ trivial _ trivial,map_zero]

end QINilpotent.PaperII.Path
