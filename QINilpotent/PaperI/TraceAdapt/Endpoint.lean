module

public import QINilpotent.PaperI.TraceCloser.Pairs

/-! One bound controls the endpoint cubics and the incoming second increments. Expand just the first slot and keep its bilinear form intact. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {B : Submodule ℝ U} {x y : U}
    {X Y : Submodule ℝ (Dual ℝ U)} {C : Submodule ℝ (U →ₗ[ℝ] Dual ℝ U)}
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Z Z' : L} {S : Action G (Hilbert μ)}
    {R : Powers.Potential S T} {A A' : Coefficients Ω U}
    {σ : DyadicLaw G} {a b d u v s t : ℝ} {l k : Dual ℝ U}
variable {ι : Type*} [Fintype ι] {c : Coordinates T ι}
    {p q : ι → ℝ} (m : Measured σ R c p)
    (pair : ∀ i, T.T (c.e i) ∈ products σ R (q i))
    (cost : ∀ i, p i + q i ≤ d)


include pair cost

theorem cubic_cost {W : Type*} {K : Set W} {f g h : ℕ → W → Ω → U}
    (b : Priced μ K c p f) (j : Sample σ R K g) (k : Sample σ R K h) :
    ScalarCost μ K d (fun n y ω => T.T (f n y ω) (g n y ω) (h n y ω)) := by
  have he (n : ℕ) (y : W) (ω : Ω) := c.first (f n y ω) (g n y ω) (h n y ω)
  rw [funext fun n => funext fun y => funext (he n y)]
  exact ScalarCost.sum Finset.univ fun i _ =>
    ((b i).mul (j.pair k (pair i))).raise (cost i)

variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    (h : Equations R e Z A) (I : Letter e σ S Z a)

include m I
theorem endpoint_bound {K : Set G} (hK : IsCompact K) :
    CostOn (K ×ˢ Icc (0:ℝ) 1) d (fun n z =>
      (endpoint_varies R (σ.act n z.1)).field
        (σ.act n z.1 * e.exp (((2^n:ℝ)^a*z.2) • Z))) := by
  have x := cubic_cost pair cost (m.incoming hK) (Sample.incoming hK) (Sample.fresh I K)
  have y := cubic_cost pair cost (m.fresh I K) (Sample.incoming hK) (Sample.fresh I K)
  refine ((x.div 3).add (y.div 6)).cost ?_
  intro n z _
  let g := σ.act (n:ℤ) z.1
  let k := e.exp (((2^n:ℝ)^a*z.2) • Z)
  refine ((endpoint_varies R g).ae (g*k)).trans ?_
  filter_upwards [R.add g k] with ω hb
  rw [endpoint,hb,add_sub_cancel_left]
  rfl

theorem incoming_bound [IsTopologicalGroup G] (ha : 0 < a)
    (hk : ∀ i, ArmCost (q i/a) (K₀ h (c.e i))) :
    IncomingCost e σ S Z a d (Loops.E c h) := by
  intro K hK
  have hf i := ((m i K hK).incoming.product
    ((hk i).fresh I.nonneg R.P K (fun n g => σ.act n g))).raise
      (d := d) (by rw [mul_div_cancel₀ _ ha.ne']; exact cost i)
  refine ((endpoint_bound m pair cost I hK).add (CostOn.sum Finset.univ (fun i _ => hf i))).congr ?_
  intro n z _
  exact (einc c h _ _).symm

end QINilpotent.PaperI.Traces
