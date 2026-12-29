module

public import QINilpotent.PaperII.OrthogonalUnits.Span

/-! The trace form on matrices, with tests for its restriction and formulas for the elementary pairings. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Matrix

variable {K I : Type*} [Field K]
    {i j k l : I} {X Y Z : Matrix I I K}
attribute [local instance 100] LieRing.ofAssociativeRing
variable [Fintype I]

def pairing (K I : Type*) [Field K] [Fintype I] : LinearMap.BilinForm K (Matrix I I K) :=
  LinearMap.mk₂ K (fun X Y => (X * Y).trace)
    (by intros; rw [Matrix.add_mul,Matrix.trace_add])
    (by intros; rw [Matrix.smul_mul,Matrix.trace_smul])
    (by intros; rw [Matrix.mul_add,Matrix.trace_add])
    (by intros; rw [Matrix.mul_smul,Matrix.trace_smul])

theorem pairing_symm (X Y : Matrix I I K) : pairing K I X Y = pairing K I Y X :=
  Matrix.trace_mul_comm _ _

theorem pairing_inv [DecidableEq I] (X Y Z : Matrix I I K) :
    pairing K I ⁅X,Y⁆ Z = pairing K I X ⁅Y,Z⁆ := by
  change (⁅X,Y⁆ * Z).trace = (X * ⁅Y,Z⁆).trace
  rw [Ring.lie_def,Ring.lie_def,Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_sub,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.trace_mul_comm (Y * X) Z,
    ← Matrix.mul_assoc,Matrix.trace_mul_cycle Z Y X]

theorem pairing_regular (P : Submodule K (Matrix I I K))
    (h : ∀ X ∈ P, (∀ Y ∈ P, pairing K I Y X = 0) → X = 0) :
    ((pairing K I).restrict P).Nondegenerate := by
  constructor
  · intro X e
    apply Subtype.ext
    apply h _ X.property
    intro Y g
    rw [pairing_symm]
    exact e ⟨Y,g⟩
  intro X e
  exact Subtype.ext (h _ X.property (fun Y g => e ⟨Y,g⟩))

namespace Signs
variable (s : Signs K I)

theorem orthogonal [CharZero K] (h : X ∈ s.skews) (g : Y ∈ s.traceless) :
    pairing K I X Y = 0 := by
  have t := s.reflect_trace (X*Y)
  rw [reflect_mul,s.mem_skews.mp h,(s.mem_traceless.mp g).1,Matrix.mul_neg,Matrix.trace_neg,
    Matrix.trace_mul_comm] at t
  replace t := t.symm
  rw [eq_neg_iff_add_eq_zero,← two_mul] at t
  exact (mul_eq_zero.mp t).resolve_left two_ne_zero

variable [DecidableEq I]

theorem pairing_rot (i j : I) (X : Matrix I I K) :
    pairing K I (s.rot i j) X = X j i - s.σ i j * X i j := by
  change (s.rot i j * X).trace = _
  rw [rot,Matrix.sub_mul,Matrix.smul_mul,Matrix.trace_sub,Matrix.trace_smul,
    trace_E_mul,trace_E_mul,smul_eq_mul]

theorem pairing_sym (i j : I) (X : Matrix I I K) :
    pairing K I (s.sym i j) X = X j i + s.σ i j * X i j := by
  change (s.sym i j * X).trace = _
  rw [sym,Matrix.add_mul,Matrix.smul_mul,Matrix.trace_add,Matrix.trace_smul,
    trace_E_mul,trace_E_mul,smul_eq_mul]

theorem pairing_diag (i j : I) (X : Matrix I I K) :
    pairing K I (diagDiff K i j) X = X i i - X j j := by
  change (diagDiff K i j * X).trace = _
  rw [diagDiff,Matrix.sub_mul,Matrix.trace_sub,trace_E_mul,trace_E_mul]

end Signs

end QINilpotent.PaperII.OrthogonalModel
