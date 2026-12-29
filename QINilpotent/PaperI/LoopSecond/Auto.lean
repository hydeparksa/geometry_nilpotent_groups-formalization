module

public import QINilpotent.PaperI.LoopSecond.List

/-! Choice of Haar measures for returning the row of a second increment. -/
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

variable [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {V κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {r : ℕ} (H : Stratified e δ i r)
    [Fintype κ] (v : Basis κ ℝ V)
    {z : κ → U} {g : Dual ℝ U → G → Hilbert μ}
    (sys : System S e (fun j => i (v j)) z T g)
    {a : κ → ℝ} {σ : DyadicLaw G} (l : Letters σ e (fun j => i (v j)) a)
    {d u : ℝ} {c : Coordinates T ι} {p : ι → ℝ} (m : Measured σ sys.R c p)
    (hf : Boxes μ σ u sys.R.f) (hu : 0 ≤ u) (x : U)
    (pair : ∀ i j, T.T x (c.e i) (c.e j) ≠ 0 → p i + p j < d)
    (hd : ∀ j, a j < d)
    (ray : ∀ j, ∃ w : ℝ, a j*w < d - a j ∧
      RayPower e (fun y p => size p (g ((T.T x).flip (z j)) y)) (i (v j)) w)

include H l m hf hu pair hd ray

theorem second_list_auto (j k : κ) (hk : d - a j < a k) :
    RayPower e (fun y p => size p (g ((T.T x).flip (z j)) y)) (i (v k)) ((d-a j)/a k) := by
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
  exact second_list_power H v sys l m hf hu x pair hd ray hν j k hk

end QINilpotent.PaperI.Loops
