module

public import QINilpotent.PaperI.LoopComparison.List

/-! Choice of compatible Haar measures and dyadic scaling for the comparison argument. -/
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
    {R : Potential S T} 
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]

variable {σ : DyadicLaw G} {w d b u : ℝ} {f : Flag.Frame T ι}
    (z : Schedule b d u w)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {j : V →ₗ[ℝ] L} {δ : Dilations G} {n : ℕ} (H : Stratified e δ j n)
    (v : Basis Bool ℝ V)
    {x : Bool → U} {y : Bool → Dual ℝ U}
    {g : Dual ℝ U → G → Hilbert μ} {k : U → G → ℝ≥0∞ → ℝ}
    (tr : Trial S e (fun b => j (v b)) x y T g k)
    (hx : x true ∈ T.first) (hy : x false = 0)
variable {P : G →* G} (π : Projection e (fun b => j (v b)) P) (B : ∀ σ, Letters σ e (fun b => j (v b)) (travel b) → Comparison π f σ d tr.R)
    (rt : ∀ l, RayPower e (fun x p => size p (g l x)) (j (v false)) (1/2))
    (κ : ∀ l v', 1 - (f.w l:ℝ)/2 + w/2 < v' → RayPower e (k (f.e l)) (j (v false)) v')
    (ray : RayPower e (fun x p => size p (g (y false) x)) (j (v false)) w)

include z H tr hx hy π B rt κ ray

theorem loop_auto (J : Geometry.Substitution H) :
    RayPower e (fun x p => size p (g (y false) x)) (j (v true)) u := by
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology G := e.exp.symm.secondCountableTopology
  let ν : Measure G := haar
  have hν := haar_log e δ ν H.smooth
  have := haar_right e δ ν H.smooth
  have := haar_inv e δ ν H.smooth
  have hp (j : Bool) : 0 < travel b j := by cases j; exact z.positive; exact zero_lt_one
  have l := weighted_letters J v _ hp
  exact loop_return z H v tr hx hy l π (B _ l) rt κ ray hν

end QINilpotent.PaperI.Loops
