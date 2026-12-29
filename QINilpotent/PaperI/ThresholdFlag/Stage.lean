module

public import QINilpotent.PaperI.ThresholdFlag.Fragment
public import QINilpotent.Common.ProductError
public import QINilpotent.Common.Congruence

/-! On the space fixed by the next stage of a central filtration, the current stage commutes with the whole group. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
open Cuts Mark
open scoped RealInnerProductSpace
universe u

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} {Y : L}
namespace Step
variable {M : Space S} {x : E}
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {c : ℕ} (C : CentralFiltration e c) {k : ℕ}

def Trivial (M : Space S) (k : ℕ) :=
  ∀ a ∈ C.stage k, ∀ x ∈ M.W, S.T (e.exp a) x = x

variable (triv : Trivial C M (k+1))
include triv

theorem agree {a b : L} (eq : a-b ∈ C.stage (k+1)) (hx : x ∈ M.W) :
    S.T (e.exp a) x = S.T (e.exp b) x := by
  have ideal : e.ideal (C.stage (k+1)) := fun z _ hw =>
    C.nested (Nat.le_succ _) (C.lower z hw)
  have he := triv _ ((C.relative_mem ideal b a).mpr eq) x hx
  rw [ExpChart.relative,e.exp.apply_symm_apply,S.mul] at he
  simpa only [S.apply_inv] using congrArg (S.T (e.exp b)) he

theorem left (a : L) (hy : Y ∈ C.stage k) (hx : x ∈ M.W) :
    S.T (e.exp a) (S.T (e.exp Y) x) = S.T (e.exp (a+Y)) x := by
  have hh := C.product_error (show a-a ∈ C.stage k by simp)
    (show Y-0 ∈ C.stage k by simpa)
  have he : e.product (a,0) = a := by simp [ExpChart.product,e.zero]
  rw [he,add_zero,sub_self,sub_zero] at hh
  simpa only [ExpChart.product,e.exp.apply_symm_apply,S.mul] using agree C triv hh hx

theorem right (a : L) (hy : Y ∈ C.stage k) (hx : x ∈ M.W) :
    S.T (e.exp Y) (S.T (e.exp a) x) = S.T (e.exp (a+Y)) x := by
  have hh := C.product_error (show Y-0 ∈ C.stage k by simpa)
    (show a-a ∈ C.stage k by simp)
  have he : e.product (0,a) = a := by simp [ExpChart.product,e.zero]
  rw [he,zero_add,sub_self,sub_zero,add_comm Y a] at hh
  simpa only [ExpChart.product,e.exp.apply_symm_apply,S.mul] using agree C triv hh hx

theorem isCentral (hy : Y ∈ C.stage k) : Central e S M Y := by
  intro g t x hx
  obtain ⟨a,rfl⟩ := e.exp.surjective g
  exact (left C triv a ((C.stage k).smul_mem t hy) hx).trans
    (right C triv a ((C.stage k).smul_mem t hy) hx).symm

end Step

end Threshold

end QINilpotent.PaperI
