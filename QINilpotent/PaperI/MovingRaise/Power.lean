module

public import QINilpotent.PaperI.MovingRaise.Inverse

/-! A strictly triangular change through the chosen projection is nilpotent, with room for one final output in the common kernel. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)

structure Raises (N : Module.End ℝ V) : Prop where
  kill : ∀ x ∈ τ.common, N x = 0
  above : ∀ i j, f.w i ≤ f.w j → row f i (N (f.e j)) = 0

def Projects (_f : Flag.Frame τ ι) (J : Module.End ℝ V) : Prop :=
  ∀ x, x - J x ∈ τ.common

noncomputable def changeBy (J U A : Module.End ℝ V) := J.comp (U * A - 1)

variable {f} {J U A N : Module.End ℝ V}

theorem Projects.row_eq (h : Projects f J) (i : ι) (x : V) :
    row f i (J x) = row f i x := by
  have e := row_zero f i (h x)
  rw [map_sub,sub_eq_zero] at e
  exact e.symm

theorem changeBy_apply (J U A : Module.End ℝ V) (x : V) :
    changeBy J U A x = J (U (A x) - x) := rfl

variable [Fintype ι]

theorem Projects.raises (h : Projects f J) (u : Triangular f U) (a : Triangular f A)
    (kill : ∀ x ∈ τ.common, changeBy J U A x = 0) : Raises f (changeBy J U A) := by
  refine ⟨kill,fun i j le => ?_⟩
  change row f i (J ((U * A) (f.e j) - f.e j)) = 0
  rw [h.row_eq,map_sub,u.mul a i j le,sub_self]

omit [Fintype ι] in
theorem Raises.project (h : Raises f N) (j : Projects f J) (x : V) :
    N (J x) = N x := by
  have e := h.kill _ (j x)
  rw [map_sub,sub_eq_zero] at e
  exact e.symm

theorem Raises.power_zero (h : Raises f N) (x : V) (k : ℕ) (i : ι)
    (hk : (lower f i).card < k) : row f i ((N^k) x) = 0 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact lower_zero f ((row f i).comp N) (fun y hy => by rw [LinearMap.comp_apply,
      h.kill y hy,map_zero]) i (h.above i) _ fun j hj =>
        ih j ((lower_lt f hj).trans_le (Nat.le_of_lt_succ hk))

theorem Raises.nil (h : Raises f N) : N^(Fintype.card ι + 1) = 0 := by
  ext x
  rw [pow_succ',mul_apply_eq_comp,LinearMap.zero_apply]
  exact h.kill _ (common_of_rows f fun i => h.power_zero _ _ i (lower_card f i))

end QINilpotent.PaperI.Moving
