module

public import QINilpotent.PaperII.SerreIdeal.Derivations
public import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-! The integral Cartan matrix is nonsingular over every field of characteristic zero. Bracketing with the simple vectors detects the coroots. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L M N : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing M] [LieAlgebra K M] [LieRing N] [LieAlgebra K N]
    [DecidableEq ι] {A : Datum ι} {d e : ι → ℤ} {i j : ι} {x y : L}
variable [Fintype ι] [CharZero K]

theorem PositiveDatum.rows (K : Type*) [Field K] [CharZero K] (h : PositiveDatum A) :
    LinearIndependent K (fun i j => (A.entry i j : K)) := by
  let M : Matrix ι ι ℤ := Matrix.of A.entry
  have t : Function.Injective M.mulVec := by
    intro d e k
    apply h.separate
    intro i
    have r := congrFun k i
    simpa [Matrix.mulVec,dotProduct,M,mark,mul_comm] using r
  have u := Matrix.nonsingular_iff_det_ne_zero.mp
    (Matrix.linearIndependent_col_iff.mp (Matrix.mulVec_injective_iff.mp t))
  have g : ((Int.castRingHom K).mapMatrix M).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact Int.cast_ne_zero.mpr u
  exact Matrix.linearIndependent_rows_of_det_ne_zero g

namespace Chevalley
variable (s : Chevalley K A L)

theorem independent (p : PositiveDatum A) (n : ∀ i, s.H i ≠ 0) : LinearIndependent K s.H := by
  apply Fintype.linearIndependent_iff.mpr
  intro c e
  apply Fintype.linearIndependent_iff.mp (p.rows K) c
  ext j
  have t : ⁅∑ i, c i • s.H i,s.X j⁆ = 0 := by rw [e,zero_lie]
  rw [sum_lie] at t
  simp only [smul_lie,s.hx,smul_smul,← Finset.sum_smul] at t
  rw [Finset.sum_apply]
  exact (smul_eq_zero.mp t).resolve_right (s.triple j (n j)).e_ne_zero

end Chevalley

end QINilpotent.PaperII.Serre
