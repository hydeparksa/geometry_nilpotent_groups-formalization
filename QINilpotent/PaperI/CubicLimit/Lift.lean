module

public import QINilpotent.PaperI.CubicLimit.Identity

/-! At the ordinary scale the lift of any fixed word converges in probability to its endpoint. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

universe u
variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]
variable {Ω T : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A R M : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    {d : ExpChart R M} {m : ℕ} (Q : CentralFiltration d m)
    {a : ExpChart A T} {n : ℕ} (P : CentralFiltration a n)
    {F : Cocycle μ A d}
    {u : G →* A} (hu : Continuous u)
variable (Y : Split P) (X : Split Q) (π : X.Layer 0 →ₗ[ℝ] V)
    {Φ : T → M} (s : F.Limit Y X Φ)
    (mark : ∀ v, π (X.project 0 (Φ (Y.pr 0 (a.exp.symm (u (H.horizontal.lift v)))))) = v)
variable (lip : ∀ ω, LipschitzWith K (original F u (X.project 0) π ω))
include hu s mark lip

theorem travel_normalised (w : List V) :
    Tendsto (fun z : ℕ × Ω => D.δ (dy z.1)
      (lifted H (original F u (X.project 0) π) (w.map (fun v => radius z.1 • v)) z.2))
      (samples μ) (𝓝 (wordPoint H w)) := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨_,hp⟩ := H.horizontal.proj_lip
  let g := fun z : ℕ × Ω => normalFirst D (dy z.1) (original F u (X.project 0) π z.2)
  have hn := travel_tendsto H hp (g := g)
    (Eventually.of_forall fun z => normal_lip (D := D) (lip z.2) (dy_pos z.1))
    (normal_first H Q P hu Y X π s mark) w
  rw [projected_travel] at hn
  apply hn.congr'
  filter_upwards with z
  simpa only [g,lifted,dy,inv_inv] using normal_travel H (lip z.2) (dy_pos z.1) w

theorem travel_cubic {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (q₃ : L →ₗ[ℝ] Z) {y : L} (hy : y ∈ stratum e i 2)
    {w : List V} (endpt : wordPoint H w = e.exp y) :
    Tendsto (fun z : ℕ × Ω => dy z.1 ^ 3 •
      reading H (q₃.comp (H.layer 2)) (original F u (X.project 0) π)
        (w.map (fun v => radius z.1 • v)) z.2) (samples μ) (𝓝 (q₃ y)) := by
  have t := travel_normalised H Q P hu Y X π s mark lip w
  rw [endpt] at t
  have l := (q₃.continuous_of_finiteDimensional.comp H.truncation.cz).continuousAt.tendsto.comp t
  have he : H.truncation.z (e.exp y) = y := by
    change H.layer 2 (e.exp.symm (e.exp y)) = y
    rw [e.exp.symm_apply_apply,H.layer_eq hy]
  simp only [Function.comp_apply,he] at l
  apply l.congr'
  filter_upwards with z
  rw [Function.comp_apply,Function.comp_apply,H.truncation.scale₃ _ (dy_pos _),map_smul]
  rfl

end QINilpotent.PaperI.Geometry
