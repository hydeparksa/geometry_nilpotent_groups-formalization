module

public import QINilpotent.PaperI.MovingPrefix.Factor

/-! Continuity of every coordinate of every power follows from continuity on individual input vectors. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {K : Type*} [MeasurableSpace K] (σ : Measure K) (A : K → Module.End ℝ V)

variable [TopologicalSpace K]
variable {f σ A} {s t : WithTop ℚ} {u v : K → ℝ} {a b : ℝ}

variable [FiniteDimensional ℝ V] (c : ∀ x, Continuous (fun k => A k x))

omit [MeasurableSpace K]
include c

theorem operator_cont {x : K → V} (cx : Continuous x) : Continuous (fun k => A k (x k)) := by
  let b := finBasis ℝ V
  have he (k : K) : A k (x k) = ∑ i, b.coord i (x k) • A k (b i) := by
    conv => lhs; rw [← b.sum_repr (x k),map_sum]
    simp only [map_smul,Basis.coord_apply]
  simp_rw [he]
  exact continuous_finsetSum _ fun i _ =>
    ((b.coord i).continuous_of_finiteDimensional.comp cx).smul (c _)

theorem power_cont (J U : Module.End ℝ V) (x : V) (n : ℕ) :
    Continuous (fun k => (changeBy J U (A k) ^ n) x) := by
  induction n with
  | zero => simp only [pow_zero,one_apply_eq_self]; exact continuous_const
  | succ n ih =>
    simp only [pow_succ',mul_apply_eq_comp,changeBy_apply]
    exact J.continuous_of_finiteDimensional.comp
      ((U.continuous_of_finiteDimensional.comp (operator_cont c ih)).sub ih)

end QINilpotent.PaperI.Moving
