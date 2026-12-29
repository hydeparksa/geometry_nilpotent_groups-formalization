module

public import QINilpotent.PaperI.VelocityPolynomial.Fields

/-! For an actual velocity the correction has derivative equal to the bracket field. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsTopologicalGroup H] {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
variable [IsProbabilityMeasure μ]
namespace Cocycle
variable {F : Cocycle μ G d} (v : F.Velocity e θ)
variable (r : F.Acts S) (strong : S.Strong)
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] (law : smoothLaw e)

noncomputable def residual (F : Cocycle μ G d) (e : ExpChart G L)
    (θ : L →ₗ[ℝ] Values M (Hilbert μ)) (b : L) (g : G) (ω : Ω) :=
  correction d (F.b g ω,rep (θ (e.Ad g b)) ω,rep (θ b) (F.shift g ω))

include v Q

omit [FiniteDimensional ℝ L] in
theorem Velocity.residual_moments (b : L) (g : G) : HasMoments μ (F.residual e θ b g) :=
  ((F.moments g).pair ((v.moments _).pair ((v.moments b).shift (F.mp g)))).poly
    (correction_poly Q)

include r strong law in
theorem Velocity.variation (a b : L) :
    Rate μ (fun t => F.residual e θ b (e.exp (t • a))) (fun _ => 0)
      (fun ω => d.ad (rep (θ a) ω) (rep (θ b) ω)) := by
  have t : Tendsto (fun t : ℝ => e.exp (t • a)) (𝓝[≠] 0) (𝓝 1) := by
    have hc : Continuous (fun t : ℝ => e.exp (t • a)) :=
      e.exp.continuous.comp (continuous_id.smul continuous_const)
    have hh := hc.tendsto 0
    simp only [zero_smul,e.zero] at hh
    exact tendsto_nhdsWithin_of_tendsto_nhds hh
  have s : Tendsto (fun t : ℝ => e.Ad (e.exp (t • a)) b) (𝓝[≠] 0) (𝓝 b) := by
    have hh := (ExpChart.ad_deriv_apply law a b).continuousAt.tendsto
    simp only [zero_smul,e.zero,e.Ad_one] at hh
    exact tendsto_nhdsWithin_of_tendsto_nhds hh
  exact correction_rate Q (v a) (v.moves s) (v.shifts r strong t b)

end Cocycle

end QINilpotent.PaperI.Scaling
