module

public import QINilpotent.PaperI.PowerExpansion.Data

/-! Ray bounds for the chosen readings supply both the fresh and the incoming estimates on every arm. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {Ω G L U Z ι κ τ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    {T : Triple U ℝ} {S : Action G (Hilbert μ)} {X : ι → L} {x : ι → U}
    {t : Triple U Z} {u : Dual ℝ U → G → Hilbert μ}
variable {f : Flag.Frame t κ} {w : ι → ℚ} {σ : DyadicLaw G} {a : ι → ℝ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [IsTopologicalGroup G] [FiniteDimensional ℝ L] {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    (H : Stratified e δ i c) [Fintype ι] (v : Basis ι ℝ V)
    {α : Type*} [Fintype α]
    (M : Measured S e (fun j => i (v j)) x t u)
    (list : Letters σ e (fun j => i (v j)) a) (A : Expansion t x a α)

def Expansion.Fits (A : Expansion t x a α) (e : ExpChart G L) (X : ι → L)
    (u : Dual ℝ U → G → Hilbert μ) : Prop :=
  ∀ k j, RayPower e (fun g p => size p (u (A.read k) g)) (X j) (A.price k / a j)

variable {A}
include H list in
theorem Expansion.Fits.bound (fit : A.Fits e (fun j => i (v j)) u)
    (sys : System S e (fun j => i (v j)) x T u) (k : α) (j : ι) :
    RowBound sys.R e σ (i (v j)) (a j) (A.read k) (A.price k) where
  box := sys.row_box H v list _ fun n =>
    ⟨_,(mul_div_cancel₀ _ (list.positive n).ne').le,fit k n⟩
  ray := by rw [sys.rows]; exact fit k j

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem Paid.active [MeasurableSpace G] [BorelSpace G] [MeasurableSpace L]
    {ν : Measure G} [IsFiniteMeasureOnCompacts ν] {F : G → Ω → ℝ} {d : ℝ} (l : Dual ℝ Z)
    (y : Z) (h : y ≠ 0 → Paid e ν σ μ d F) :
    Paid e ν σ μ d (fun g ω => l y * F g ω) := by
  by_cases a₀ : y = 0
  · exact Paid.of_zero fun g ω => by rw [a₀,map_zero,zero_mul]
  exact (h a₀).mul _

end QINilpotent.PaperI.Powers
