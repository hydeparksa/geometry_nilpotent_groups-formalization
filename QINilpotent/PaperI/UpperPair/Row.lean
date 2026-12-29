module

public import QINilpotent.PaperI.UpperPair.Physical

/-! Invariance implies the fourth-layer condition. A scalar row surviving on the third layer must have at least one active coordinate. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace
open Transport Discrepancy

variable {M U : Type*} [LieRing M] [LieAlgebra ℝ M] [AddCommGroup U] [Module ℝ U]
    {I : LieIdeal ℝ M} (V : Piece I (second I) U) {p : Dual ℝ M}
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] {m : L →ₗ[ℝ] M}
    {n : ℕ} (A : Diagonal (tensor V p) (Fin n))

theorem reading_of_invariant (inv : ∀ a : M, ∀ b ∈ third I, p ⁅a,b⁆ = 0) :
    Reading I p m := by
  refine ⟨?_,fun a => inv (m a)⟩
  have he : (fourth I).toSubmodule ≤ LinearMap.ker p := by
    rw [Detection.fourth,LieSubmodule.lieIdeal_oper_eq_linear_span',Submodule.span_le]
    rintro _ ⟨a,_,b,hb,rfl⟩
    exact inv _ b hb
  exact fun _ hx => he hx

include A in
theorem active (h : Reading I p m) {z : M} (hz : z ∈ third I) (ne : p z ≠ 0) :
    Nonempty (Fin n) := by
  by_contra! empty
  have zero : ∀ x, x ∈ (tensor V p).first :=
    fun x => (A.first x).mpr fun i => isEmptyElim i
  have he : (third I).toSubmodule ≤ LinearMap.ker p := by
    rw [third,LieSubmodule.lieIdeal_oper_eq_linear_span',Submodule.span_le]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    have le : (second I).toSubmodule ≤ LinearMap.ker (p.comp (bracket M x)) := by
      rw [Mark.second,LieSubmodule.lieIdeal_oper_eq_linear_span',Submodule.span_le]
      rintro _ ⟨a,ha,b,hb,rfl⟩
      exact (h.project V hx ha hb).symm.trans ((tensor V p).mem_first.mp (zero _) _ _)
    exact le hy
  exact ne (he hz)

end QINilpotent.PaperI.Upper
