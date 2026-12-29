module

public import QINilpotent.PaperII.Path.Commute

/-! At the middle level the only lowering which can leave the
top is the first simple one. Subsequent lowerings kill the top vector
and preserve its centraliser. -/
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

theorem Marked.middle_word (p : Marked (fullGroup H.horizontal) Y μ α J η)
    (wall : Commutes e i (piece μ {α})) (m : x ∈ hSpace T μ)
    (w : Parabolic.Word (fullGroup H.horizontal) μ J ν y) (l : 0 ≤ ν (coroot η)) :
    e.ad (i x) (i y) = 0 := by
  induction w with
  | start b => exact wall _ (start_le _ _ m) _ (start_le _ _ b)
  | @lower ν y β X w b z ih =>
    rw [LinearMap.sub_apply] at l
    by_cases q : β = α
    · subst β
      by_cases n : y = 0
      · simp [n]
      rw [p.shape.value] at l
      have t := p.upper p.route.nodes p.nonnegative (in_weights w n)
      rw [p.height] at t
      have v := w.weight
      rw [p.upper_weight (in_weights w n) (by linarith)] at v
      exact wall _ (start_le _ _ m) _
        (preserves (AddSubmonoid.subset_closure (mem_singleton α)) z _ (start_le _ _ v))
    rw [p.shape.other b q,sub_zero] at l
    have d := derivative (H := H) z.1 (ih l)
    have k := p.kill p.highest (p.route.nodes b).1 (fun a => q (p.only _ b a)) z m
    simpa [k] using d

theorem Marked.middle (p : Marked (fullGroup H.horizontal) Y μ α J η)
    (wall : Commutes e i (piece μ {α})) (m : x ∈ hSpace T μ) (u : UnitLowering (fullGroup H.horizontal) η X) :
    e.ad (i x) (i (X x)) = 0 := by
  by_cases n : X x = 0
  · simp [n]
  have t : X x ∈ hSpace T (μ-η) := by rw [sub_eq_add_neg]; exact root_shift u.1 m
  have b : μ-η ∈ Parabolic.weights μ J := ⟨mem_weights.mpr ⟨_,t,n⟩,
    by rw [sub_sub_cancel]; exact p.route.loss⟩
  have q : hSpace T (μ-η) ≤ central e i x :=
    (p.at_piece p.route.nodes b).trans (Submodule.span_le.mpr fun _ w =>
      p.middle_word wall m w p.middle_weight.ge)
  exact q t

end QINilpotent.PaperII.Path
