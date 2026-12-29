module

public import QINilpotent.PaperI.PowerPhysical.Groups

/-! The first observation and its speed are exactly the physical integral and the physical fluctuation, with no choice of higher marking left in either expression. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

universe u
variable {Ω L : Type u} {G U Z ι κ A B : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group A] [MetricSpace A]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [NormedAddCommGroup B] [NormedSpace ℝ B] {a : ExpChart A B}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    {T : Triple U ℝ} {S : Action G (Hilbert μ)} {X : ι → L} {Y : ι → B}
    {x : ι → U} {t : Triple U Z} {r : A →* G} {w : ι → ℚ}
    {η : Dual ℝ U → L →ₗ[ℝ] Hilbert μ} (hS : S.Strong) (hr : Continuous r)
    (phys : ∀ j, ∀ b : ℝ, r (a.exp (b • Y j)) = e.exp (b • X j))
    (sys : System (action S r) a Y x T (fun l g => Scalar.integral e S (η l) (r g)))

include phys hS in
theorem physical_speed (l : Dual ℝ U) (j : ι) :
    (sys.equations j).speed l = η l (X j) := by
  have E := (sys.equations j).row_velocity l 1
  simp only [one_mul,sys.rows,phys,Action.one] at E
  exact E.unique (Scalar.derivative hS (X j))

variable [MeasurableSpace A] [BorelSpace A] (ν : Measure A) [IsHaarMeasure ν]
    (σ : DyadicLaw A)

theorem physical_row [FiniteDimensional ℝ L] (l : Dual ℝ U) (d : ℝ) :
    observe ν σ a d (sys.R.first.map l) = atHeight d
      (sampled a ν σ (fun g => Scalar.integral e S (η l) (r g))
        ((integral_continuous (e := e) (α := η l) hS).comp hr)) := by
  apply congrArg (atHeight d)
  refine paired_congr (hF := sample_cont σ (sys.R.regular l).continuous)
    (hU := sample_cont σ ((integral_continuous (e := e) (α := η l) hS).comp hr)) fun n g => ?_
  change sys.R.row l _ = _
  rw [sys.rows]
  rfl

def ListSquares [MeasurableSpace B] (e : ExpChart G L) (S : Action G (Hilbert μ))
    (X : ι → L) (w : ι → ℚ) (η : Dual ℝ U → L →ₗ[ℝ] Hilbert μ) (f : Flag.Frame t κ)
    (a : ExpChart A B) (r : A →* G) (σ : DyadicLaw A) (ν : Measure A) [IsHaarMeasure ν] : Prop :=
  ∀ k, (∃ h, High (Square μ) (ν.map a.exp.symm) (atHeight (f.w k:ℝ)
    (sampled a ν σ (fun g => Scalar.integral e S (η (reading f k)) (r g)) h))) ∧
    ∃ p : ℕ → Hilbert μ, ∀ j, (f.w k:ℝ) < (w j:ℝ)+1/2 → ∃ z : ℕ → Hilbert μ,
      ReturnWindow e S (X j) ((w j:ℝ)+1/2) (f.w k:ℝ) (η (reading f k) (X j)) p z

end QINilpotent.PaperI.Powers
