module

public import QINilpotent.PaperII.ShortWall.Commute

/-! Paper II, short:face. Every proper face containing an active node commutes. Under the deletion condition an inactive node lies outside and every full loss is reached from the highest line. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Variation MatrixGroup Orbit Retract Adapted Roots
open QINilpotent.PaperII.Span Strings Diagram Parabolic
open Stratified Admissible Flow
open scoped InnerProduct
open FaceOrbit
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}
    {J : Set (T →ₗ[ℝ] ℝ)}

theorem Context.face (r : Context H vol B) (p : Generated (fullGroup H.horizontal) Y μ)
    (l : finrank ℝ (hSpace T μ) = 1) (j : J ⊆ nodes (fullGroup H.horizontal) Y)
    (a : ∃ α ∈ J, α ∈ active (fullGroup H.horizontal) Y μ) (h : piece μ J ≠ ⊤) :
    Path.Commutes e i (piece μ J) ∧ (FaceOrbit.Wide (fullGroup H.horizontal) Y μ J →
      (∃ β ∈ nodes (fullGroup H.horizontal) Y, β ∉ J ∧ β ∉ active (fullGroup H.horizontal) Y μ) ∧
      ∀ x ∈ hSpace T μ, x ≠ 0 → ∀ ξ, Wall.Full J ξ → Wall.Reached (fullGroup H.horizontal) μ ξ x) := by
  by_cases z : ¬Path.Commutes e i (piece μ J) ∨ FaceOrbit.Wide (fullGroup H.horizontal) Y μ J
  case neg => exact ⟨of_not_not fun n => z (.inl n),fun w => (z (.inr w)).elim⟩
  obtain ⟨Z,o⟩ := outside p.toChamber j
  let d := Loss.quotient p o
  have v : d.row 0 = piece μ J := Loss.quotient_row p o
  have s := face_simple p j o l
  obtain ⟨x,m,n⟩ := mem_weights.mp p.highest.occurs
  change x ∈ hSpace T μ at m
  have t : x ∈ d.row 0 := v.symm ▸ (start_le μ J m)
  have f : FaceRank H (d.row 0) := by rw [v]; exact face_rank p j o l z
  obtain ⟨P⟩ := r.projected d ((Submodule.ne_bot_iff _).mpr ⟨x,t,n⟩) (by rwa [v]) f
  obtain ⟨b,hb⟩ := P.nonzero (fun _ => s.images _) (fun _ => s.tests _)
  have pos := d.positive b.property
  obtain ⟨γ,A,u⟩ := leader Y hb
  have w := witness p j o pos m n u
  obtain ⟨α,k,i₀⟩ := a
  have inactive : γ ∉ active (fullGroup H.horizontal) Y μ := w.mixed p j m n k i₀
  have c := u.commutes_face pos s t n (p.kill p.highest w.positive inactive u.root m)
  rw [← v]
  refine ⟨c,fun _ => ⟨active_outside p o w.positive ?_ inactive,?_⟩⟩
  · change 0 < γ d.direction
    rwa [← d.eval,u.outside]
  intro y m₀ n₀ ξ a₀
  exact (witness p j o pos m₀ n₀ u).reached p j m₀ a₀

end QINilpotent.PaperII.Short
