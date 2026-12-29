module

public import QINilpotent.PaperI.LoopKappa.Drift

/-! The two-letter improvement on a group with arbitrary weighted substitutions. -/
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

namespace Kappa
variable {σ : DyadicLaw G} {w h a u : ℝ} {f : Flag.Frame T ι} {i : ι}
    (z : Range f i h w a u)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {j : V →ₗ[ℝ] L} {δ : Dilations G} {n : ℕ} (H : Stratified e δ j n)
    (v : Basis Bool ℝ V)
    {x : Bool → U} {y : Bool → Dual ℝ U}
    {g : Dual ℝ U → G → Hilbert μ} {k : U → G → ℝ≥0∞ → ℝ}
    (tr : Trial S e (fun b => j (v b)) x y T g k)
    (hx : x true = f.e i) (hy : x false = 0)
variable (mt : ∀ l, RayPower e (fun x p => size p (g (reading f l) x)) (j (v false)) (half f l))
    (ms : ∀ l, RayPower e (fun x p => size p (g (reading f l) x)) (j (v true))
      ((f.w l:ℝ) / ((f.w i:ℝ)+1/2)))
    (rt : ∀ l, RayPower e (fun x p => size p (g l x)) (j (v false)) (1/2))
    (rs : ∀ l, RayPower e (fun x p => size p (g l x)) (j (v true)) 1)
variable (zero : ∀ g, k 0 g 2 = 0)
    (κ : AtHeight f (fun l d => RayPower e (k (f.e l)) (j (v false)) d) h)
    (ray : RayPower e (fun x p => size p (g (y false) x)) (j (v false)) w)
variable (base : RayPower e (k (f.e i)) (j (v false)) 1)
    (little : LittleRay e (j (v false)) (k (f.e i)))

include z tr hx hy mt ms rt rs zero κ ray base little H

theorem improve_auto (J : Geometry.Substitution H) : RayPower e (k (f.e i)) (j (v false)) u := by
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
  have hp (b : Bool) : 0 < weights a b := by cases b; exact zero_lt_one; exact z.positive
  have letters := weighted_letters J v _ hp
  exact improve z H v tr hx hy letters mt ms rt rs zero κ ray hν base little

end Kappa

end QINilpotent.PaperI.Loops
