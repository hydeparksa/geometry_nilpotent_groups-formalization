module

public import QINilpotent.PaperII.TraceCasimir.Internal

/-! The trace form on the actual image is non-degenerate. Its radical is an ideal, so the trace test on the individual coroots suffices. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {F G : End K W} {x y : W}
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι : Type*} [DecidableEq ι] {A : Datum ι} (t : Chevalley K A (End K W))

noncomputable def tracePair : LinearMap.BilinForm K t.generated :=
  ((LinearMap.mul K (End K W)).compr₂ (LinearMap.trace K W)).compl₁₂
    t.generated.incl.toLinearMap t.generated.incl.toLinearMap

theorem trace_symm (x y : t.generated) : tracePair t x y = tracePair t y x :=
  LinearMap.trace_mul_comm K x.val y.val

theorem trace_inv (x y z : t.generated) :
    tracePair t ⁅x,y⁆ z = tracePair t x ⁅y,z⁆ :=
  LinearMap.trace_lie_mul_eq x.val y.val z.val

noncomputable def radical : LieIdeal K t.generated where
  toSubmodule := (tracePair t).ker
  lie_mem := by
    intro x y m
    change tracePair t y = 0 at m
    change tracePair t ⁅x,y⁆ = 0
    apply LinearMap.ext
    intro z
    rw [← lie_skew x y,map_neg,LinearMap.neg_apply,trace_inv,m]
    simp

variable [CharZero K] [Fintype ι] [FiniteDimensional K W]

theorem trace_separates (p : PositiveDatum A) (d : ∀ i, IntegralWeights (t.H i))
    (x : t.generated) (h : ∀ y, tracePair t x y = 0) : x = 0 := by
  apply t.detect p (radical t) _ (show x ∈ (tracePair t).ker from LinearMap.ext h)
  intro i e
  apply (d i).zero_of_trace
  change tracePair t (t.internal.H i) = 0 at e
  exact DFunLike.congr_fun e (t.internal.H i)

theorem trace_nondegenerate (p : PositiveDatum A) (d : ∀ i, IntegralWeights (t.H i)) :
    (tracePair t).Nondegenerate :=
  ⟨trace_separates t p d, fun x m => trace_separates t p d x
    (fun y => (trace_symm t x y).trans (m y))⟩

end QINilpotent.PaperII.Serre
