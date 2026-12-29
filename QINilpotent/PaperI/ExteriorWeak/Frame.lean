module

public import QINilpotent.PaperI.CycleFour.Extend
public import QINilpotent.PaperI.SmoothOrbit.Centred
public import QINilpotent.PaperI.ExteriorLong.Interface

/-! Graph tests in the fourth moment space separate the second
moment space. Derivatives of their translates depend continuously on the base. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Scaling Areas Transfer
open scoped RealInnerProductSpace
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)} {R : FourthAction S}
    {X Y : L} {u : Fourth μ} {d : L →ₗ[ℝ] Fourth μ}
variable (R : FourthAction S) (α : L →ₗ[ℝ] Fourth μ) {c : ℕ} (C : CentralFiltration e c)
    (strong : S.Strong) (closed : Scalar.Closed S e (Window.lower α))
    (graph : R.Graph e u d)

include strong in
theorem separate_four (law : smoothLaw e) {x y : Hilbert μ}
    (h : ∀ u d, R.Graph e u d → ⟪x,embed u⟫ = ⟪y,embed u⟫) : x = y := by
  apply Action.separate strong law
  intro z hz
  have ext : ∀ z d, S.Graph e z d → ⟪x,z⟫ = ⟪y,z⟫ := by
    intro w f hw
    have hh := extend_four strong law R (∅ : Finset Unit) (fun _ => 0) (fun _ => 0)
      (x-y) (fun v j hv => by rw [Finset.sum_empty,inner_sub_left,h v j hv,sub_self]) hw
    rwa [Finset.sum_empty,inner_sub_left,eq_comm,sub_eq_zero] at hh
  exact ext z ((PaperII.Weak.gradient e (fun g => S.T g z) 1).toLinearMap) (fun t => hz.hasD law t)

variable (e) in
noncomputable def translated (d : L →ₗ[ℝ] Fourth μ) (g : G) : L →ₗ[ℝ] Fourth μ :=
  (R.T g).toLinearMap.comp (d.comp (e.Ad g⁻¹).toLinearMap)

theorem translated_cont (X : L) : Continuous (fun g => translated e R d g X) := by
  have hc : Continuous (fun g : G => e.Ad g⁻¹ X) := by
    have hh := e.exp.symm.continuous.comp
      ((continuous_inv.mul (continuous_const (y := e.exp X))).mul continuous_id)
    exact (show (fun g : G => e.Ad g⁻¹ X) =
      e.exp.symm ∘ (fun g : G => g⁻¹ * e.exp X * g) from funext fun g => by
        apply e.exp.injective
        simp [e.exp_Ad]) ▸ hh
  exact Parallel.continuous_pair (T := fun g => (R.T g).toLinearMap.comp d)
    (w := fun g => e.Ad g⁻¹ X) (fun z => R.strong _) fun l =>
      l.continuous_of_finiteDimensional.comp hc

include graph in
omit [FiniteDimensional ℝ L] in
theorem translated_graph (g : G) : R.Graph e (R.T g u) (translated e R d g) := by
  intro X
  have he (t : ℝ) : e.exp (t • X) * g = g * e.exp (t • e.Ad g⁻¹ X) := by
    rw [← map_smul (e.Ad g⁻¹),e.exp_Ad,inv_inv,← mul_assoc,mul_inv_cancel_left]
  unfold FourthAction.HasD
  simp_rw [← mul_apply_eq_comp,← map_mul,he,map_mul,mul_apply_eq_comp]
  exact (R.T g).hasFDerivAt.comp_hasDerivAt _ (graph _)

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem four_derivative (X : L) :
    HasDerivAt (fun t : ℝ => Window.increment R e α (e.exp (t • X))) (α X) 0 := by
  have step (t : ℝ) : Window.increment R e α (e.exp (t • X)) =
      ∫ s : ℝ in 0..t, Window.arc R e α X s := by
    apply embed_injective
    rw [Window.embed_increment,Scalar.line,
      ← embed.intervalIntegral_comp_comm ((Window.arc_cont _).intervalIntegrable _ _)]
    simp only [Window.arc,← R.lift]
    rfl
  have hc : Continuous (Window.arc R e α X) := Window.arc_cont _
  simpa only [step,show Window.arc R e α X 0 = α X by
      rw [Window.arc,zero_smul,e.zero,map_one,one_apply_eq_self]]
    using intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable (0:ℝ) 0) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

end Exterior

end QINilpotent.PaperI
