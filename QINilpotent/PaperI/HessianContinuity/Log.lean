module

public import QINilpotent.PaperI.HessianContinuity.Identity

/-! Continuity of the actual logarithm and the shifted velocities at every point, in all finite moments. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsTopologicalGroup H] {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
    [IsProbabilityMeasure μ] {F : Cocycle μ G d} (v : F.Velocity e θ)

variable [IsTopologicalGroup G] (law : smoothLaw e)

include v Q law in
theorem log_approaches [FiniteDimensional ℝ L] (g : G) : Approaches μ (𝓝 g) F.b (F.b g) := by
  have t : Tendsto (fun h => g⁻¹*h) (𝓝 g) (𝓝 1) := by
    simpa only [Pi.mul_apply,inv_mul_cancel] using!
      ((continuous_const (y := g⁻¹)).mul continuous_id').tendsto g
  have z := (limit_zero ((identity_limit Q v law).comp t)).shift (F.mp g)
  have he := ((Approaches.fixed (F.moments g)).pair z).poly (Cocycle.product_poly Q)
  apply he.congr
  · apply Eventually.of_forall
    intro k
    have r := F.rule g (g⁻¹*k)
    rw [mul_inv_cancel_left] at r
    exact r.symm
  · exact Eventually.of_forall fun _ => by simp [ExpChart.product,d.zero]

omit [IsTopologicalGroup H] [IsTopologicalGroup G] in
include v in
theorem shifted_approaches (r : F.Acts S) (strong : S.Strong) (X : L) (g : G) :
    Approaches μ (𝓝 g) (fun k ω => rep (θ X) (F.shift k ω))
      (fun ω => rep (θ X) (F.shift g ω)) := by
  apply Approaches.coordinates
  intro l
  let x := θ X l
  have hx : All x := v.all X l
  have h : Approaches μ (𝓝 g) (fun k => ⇑(S.T k x)) ⇑(S.T g x) := by
    apply Approaches.of_two (r.spatial.all g hx) (Eventually.of_forall (fun k => r.spatial.all k hx))
    · have he := (strong x).tendsto g
      rw [tendsto_iff_norm_sub_tendsto_zero] at he
      apply he.congr'
      exact Eventually.of_forall fun k => (size_two _).symm.trans (lp_ae _ (Lp.coeFn_sub _ _))
    · intro p _ _
      exact ⟨size p x,Eventually.of_forall fun k => (r.spatial.size_eq k x p).le⟩
  exact h.congr (Eventually.of_forall fun _ => r.shift_real _ _ _) (r.shift_real _ _ _)

end QINilpotent.PaperI.Powers
