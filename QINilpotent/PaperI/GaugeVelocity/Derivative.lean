module

public import QINilpotent.PaperI.GaugeVelocity.Transform

/-! The derivative of the transformed cocycle in all finite moments. -/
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
variable {F : Cocycle μ G d} (r : F.Acts S)
variable {b : Values M (Hilbert μ)} (hb : HasMoments μ (rep b))
variable (v : F.Velocity e θ) (strong : S.Strong) {δ : L →ₗ[ℝ] Values M (Hilbert μ)}
    (hd : ∀ a f, S.HasD e a (b f) (δ a f)) (hm : ∀ a, HasMoments μ (rep (δ a)))

include v strong hd hm

theorem Velocity.change_rate (a : L) :
    Rate μ (fun t => (r.change Q hb).b (e.exp (t • a))) (fun _ => 0)
      (fun ω => gauge d (rep b ω) (rep (δ a) ω) (rep (θ a) ω)) := by
  have tr := r.spatial.rate strong (hd a) hb (hm a)
  have hh := (Rate.fixed hb).pair ((v a).pair tr)
  have h := hh.chain (u := fun ω => gauge d (rep b ω) (rep (δ a) ω) (rep (θ a) ω))
    (change_poly Q) (Eventually.of_forall fun _ => change_derivative D.smooth _ _ _)
  simp only [change_zero] at h
  exact h

theorem Velocity.gauge_moments (Q : Split D) (r : F.Acts S) (hb : HasMoments μ (rep b))
    (a : L) : HasMoments μ (fun ω => gauge d (rep b ω) (rep (δ a) ω) (rep (θ a) ω)) :=
  (v.change_rate Q r hb strong hd hm a).velocity

end Cocycle

end QINilpotent.PaperI.Scaling
