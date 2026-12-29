module

public import QINilpotent.PaperI.LoopRows.Shift
public import QINilpotent.PaperI.LoopRows.Endpoint
public import QINilpotent.PaperI.LoopRows.Algebra

/-! The change in the density is the derivative of an endpoint polynomial plus shifted unmarked second velocities. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} [Fintype ι]
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X Y : L} {S : Action G (Hilbert μ)}
    {R : Potential S T} {A B : Coefficients Ω U}
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
variable (b : Coordinates T ι) (h : Equations R e X A)

noncomputable def lowerProduct (b : Coordinates T ι) (h : Equations R e X A)
    (g y : G) (i : ι) :=
  product (R.row (b.r i) g) (S.T g ((unmarked_varies h (b.e i)).field y))

theorem lowerProduct_ae (g y : G) (i : ι) :
    ⇑(lowerProduct b h g y i) =ᵐ[μ] fun ω =>
      b.r i (R.f g ω) * unmarked R A (b.e i) y (R.P.shift g ω) := by
  let k := unmarked_varies h (b.e i)
  refine (product_ae ((R.regular _).all g) (R.P.all _ (k.regular.all y))).trans ?_
  filter_upwards [R.row_ae (b.r i) g,shifted_ae R.P (k.ae y) g] with ω hr hk
  rw [hr,hk]

theorem density_difference (g y : G) :
    E b h (g*y) - S.T g (E b h y) =
      (rate_varies h g).field (g*y) + ∑ i, lowerProduct b h g y i := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (E b h (g*y)) (S.T g (E b h y)),
    Lp.coeFn_add ((rate_varies h g).field (g*y)) (∑ i, lowerProduct b h g y i),
    Lp.coeFn_fun_finsetSum Finset.univ (lowerProduct b h g y),
    ae_all_iff.mpr (lowerProduct_ae b h g y), (rate_varies h g).ae (g*y),
    (density_varies b h).ae (g*y),shifted_ae R.P ((density_varies b h).ae y) g,
    R.add g y,velocity_mul h g y,
    ae_all_iff.mpr fun i => shift_mul R.P (h.lower (b.e i)).all g y]
    with ω h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  rw [h₁,h₂,Pi.sub_apply,Pi.add_apply,h₃,h₅]
  unfold E
  rw [h₆,h₇]
  simp only [h₄,unmarked,density,endpointRate,h₈,h₉,h₁₀,add_sub_cancel_left]
  exact b.increment _ _ _ (fun i => A.lower (b.e i) (R.P.shift y (R.P.shift g ω)))

end QINilpotent.PaperI.Loops
