module

public import QINilpotent.PaperI.CubicLimit.Words

/-! The limit at the outer scale reads the entire selected component of the attained logarithm. -/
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

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {q : M →ₗ[ℝ] Z} {q₃ : L →ₗ[ℝ] Z} {F' : Cocycle μ A d}
    {B : Type*} [AddCommGroup B] [Module ℝ B] {q₂ : L →ₗ[ℝ] B}
    {j : V →ₗ[ℝ] X.Layer 0} {ℓ₁ : M →ₗ[ℝ] V} {ℓ₂ : M →ₗ[ℝ] B × (V →ₗ[ℝ] Z)}
    {ε : ℝ} (h : PathEstimates H (X.project 0) j π q₂ q₃ F F' u ℓ₁ ℓ₂ q ε)
include hu s mark lip h

theorem cubic_reading {y : L} (hy : y ∈ stratum e i 2) :
    RayReading μ 3 (fun t ω => q (F'.b (u (e.exp (t • y))) ω)) (q₃ y) := by
  obtain ⟨w,hw⟩ := words_onto H (e.exp y)
  have t := (travel_cubic H Q P hu Y X π s mark lip q₃ hy hw).sub
    (cubic_saving h.pos h.top w)
  rw [sub_zero] at t
  apply t.congr'
  filter_upwards with z
  have he : D.δ (radius z.1) (e.exp y) = e.exp ((radius z.1)^3 • y) := by
    rw [← D.linear_exp e (radius_pos z.1),H.weight hy (radius_pos _)]
  simp only [wordLog,atWord,word_scale H (radius_pos _),hw,he,smul_sub,sub_sub_cancel]

end QINilpotent.PaperI.Geometry
