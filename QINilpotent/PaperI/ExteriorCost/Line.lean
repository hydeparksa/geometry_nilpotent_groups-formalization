module

public import QINilpotent.PaperI.ExteriorCost.Charge

/-! Fresh motion along a physical letter. The restriction of a scalar
integral to an exponential line is the primitive of its velocity. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Scaling Areas Transfer
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {A W : Type*} [Group A] [MetricSpace A]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {d : ExpChart A W}
    {σ : DyadicLaw A} {r : A →* G} {Y : L} {D : W} {a s : ℝ}
    (phys : ∀ t : ℝ, r (d.exp (t • D)) = e.exp (t • Y))
    {α : L →ₗ[ℝ] Hilbert μ}

include phys

theorem scalar_fresh [IsProbabilityMeasure μ] (I : Letter d σ (Transfer.pull S r) D a)
    (hy : All (α Y)) (h : RayPower e (fun x p => size p (Scalar.integral e S α x)) Y s) :
    I.flow.Fresh s (α Y) := by
  obtain ⟨K,hK,k⟩ := h
  refine ⟨K,hK,fun b hb t ht => ?_⟩
  have he : Scalar.integral e S α (e.exp (t • Y)) = I.flow.primitive t (α Y) := by
    rw [Scalar.line]
    have eq : Scalar.segment e S α Y = fun u => I.flow.T u (α Y) := by
      funext u
      rw [I.flow_apply]
      change _ = S.T (r _) _
      rw [phys]; rfl
    rw [eq]; rfl
  refine ⟨?_,?_⟩
  · exact (I.flow.regular hy).all t
  · dsimp only
    rw [← he]
    exact k b hb t ((abs_of_nonneg ht.1).le.trans ht.2)

variable [IsTopologicalGroup G] {c : ℕ} (C : CentralFiltration e c)
    (strong : S.Strong) (closed : Scalar.Closed S e α)
include C strong closed in
theorem scalar_on_list [FiniteDimensional ℝ L] :
    Velocity d (Transfer.pull S r) D (Scalar.integral e S α ∘ r) (α Y) := by
  intro g
  simp only [Function.comp_apply,map_mul,phys]
  exact scalar_velocity C strong closed Y _

end Exterior

end QINilpotent.PaperI
