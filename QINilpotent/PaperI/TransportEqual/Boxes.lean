module

public import QINilpotent.PaperI.TransportEqual.Coordinates
public import QINilpotent.PaperI.PowerMeasured.Output

/-! The two kinds of coordinate bounds on arbitrary lists. Only the products of the physical powers by the letter lengths enter the area cost. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α : Type*} [Fintype α] [FiniteDimensional ℝ L]
    (H : Stratified e δ i c) (v : Basis α ℝ V)
    {σ : DyadicLaw G} {a : α → ℝ} {S : Action G (Hilbert μ)}
    {f : Dual ℝ U → G → Hilbert μ} {m : α → U} {s b : ℝ}
    (sys : Powers.System S e (fun j => i (v j)) m T f)

structure ListBounds (T : Triple U ℝ) (e : ExpChart G L) (X : α → L)
    (a : α → ℝ) (f : Dual ℝ U → G → Hilbert μ) (s b : ℝ) : Prop where
  raw : RawRows e X f
  regular : ∀ l ∈ (radical T).dualAnnihilator, ∀ j,
    ∃ r : ℝ, a j*r ≤ s ∧ RayPower e (rowSize f l) (X j) r
  measured : ∀ l ∈ T.common.dualAnnihilator, ∀ j,
    ∃ r : ℝ, a j*r ≤ b ∧ RayPower e (rowSize f l) (X j) r

namespace ListBounds
variable (list : Letters σ e (fun j => i (v j)) a)
    (h : ListBounds T e (fun j => i (v j)) a f s b)
include H list h

theorem boxes {κ : Type*} [Fintype κ] (z : Basis κ ℝ U) :
    Loops.Measured σ sys.R (splitCoordinates T z) (pairHeight κ s b) := by
  rintro (j|j)
  · exact sys.row_box H v list _ (h.regular _ (split_regular z T j))
  exact sys.row_box H v list _ (h.measured _ (split_measured z T j))

theorem full (length : ∀ j, a j ≤ 1) : Boxes μ σ 1 sys.R.f :=
  sys.box H v list zero_le_one fun l j => ⟨1,by rw [mul_one]; exact length j,h.raw l j⟩

end ListBounds

end QINilpotent.PaperI.Transport
