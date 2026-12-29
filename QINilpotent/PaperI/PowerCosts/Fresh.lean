module

public import QINilpotent.PaperI.PowerCosts.Sums

/-! A scalar cost on an arm records the incoming box and the power on every fresh subinterval, in the same units. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {Ω G L U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} [AddCommGroup U] [Module ℝ U]
    {S : Action G (Hilbert μ)} {X : L} {a s v w d : ℝ} {T : Triple U ℝ} {R : Potential S T}
    {B : Coefficients Ω U} (I : Letter e σ S X a) (E : Equations R e X B)
    {l m p : Dual ℝ U}

structure RowBound (R : Potential S T) (e : ExpChart G L) (σ : DyadicLaw G)
    (X : L) (a : ℝ) (l : Dual ℝ U) (s : ℝ) : Prop where
  box : BoxCost s (sample σ (R.row l))
  ray : RayPower e (fun g p => size p (R.row l g)) X (s/a)

include E I in
theorem RowBound.fresh (h : RowBound R e σ X a l s) :
    I.flow.Fresh (s/a) (E.speed l) := by
  obtain ⟨K,hK,k⟩ := h.ray
  refine ⟨K,hK,fun r hr t ht => ?_⟩
  dsimp only
  rw [← Returns.flow_value I (R.row_add l) (E.row_velocity l)]
  exact ⟨(R.regular l).all _,k r hr t ((abs_of_nonneg ht.1).le.trans ht.2)⟩

theorem speed_shift (l : Dual ℝ U) (n : ℕ) (g : G) :
    ⇑(shifted σ S (E.speed l) n g) =ᵐ[μ]
      fun ω => l (B.v (R.P.shift (σ.act n g) ω)) :=
  (R.P.apply _ _).trans ((R.P.mp _).quasiMeasurePreserving.ae_eq_comp (E.speed_ae l))

theorem area_ae (l m : Dual ℝ U) (n : ℕ) (g : G) :
    ⇑(product (sample σ (R.row l) n g) (shifted σ S (E.speed m) n g)) =ᵐ[μ]
      fun ω => l (R.f (σ.act n g) ω) * m (B.v (R.P.shift (σ.act n g) ω)) :=
  (product_ae ((R.regular l).all _) (R.P.all _ (E.speed_poly m).all)).trans
    ((R.row_ae l _).mul (speed_shift E m n g))

variable [IsProbabilityMeasure μ]

theorem area_cont (l m : Dual ℝ U) (n : ℕ) :
    Continuous (fun g => product (sample σ (R.row l) n g) (shifted σ S (E.speed m) n g)) :=
  (((R.regular l).comp (σ.cont _)).product
    (shifted_regular σ R.P R.strong (E.speed_poly m).all n)).continuous

end QINilpotent.PaperI.Powers
