module

public import QINilpotent.PaperI.ScaleLayers.Velocity
public import QINilpotent.Common.ProductError

/-! A gain of one weight for the variation of the logarithmic equation in its base point. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c}

namespace Split
variable (P : Split C)
variable [FiniteDimensional ℝ L]

theorem psi_gain {k : ℕ} {a b : L} (h : a-b ∈ series C k) (v : L) :
    e.psi a v - e.psi b v ∈ series C (k+1) := by
  let N := series C (k+1)
  have : IsClosed (N : Set L) := N.isClosed_of_finiteDimensional
  let f (s : ℝ) := e.product (a,s • v) - e.product (b,s • v) - (a-b)
  have eq : N.mkQL ∘ f = fun _ => 0 := by
    funext s
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    have hh := (intrinsic C).product_error h
      (show s • v - s • v ∈ series C k by rw [sub_self]; exact Submodule.zero_mem _)
    change f s ∈ N
    unfold f
    convert hh using 1 <;> first | rfl | abel
  have der := ((product_der C a v 0).fun_sub (product_der C b v 0)).sub_const (a-b)
  have hd := N.mkQL.hasFDerivAt.comp_hasDerivAt 0 der
  change HasDerivAt (N.mkQL ∘ f) _ 0 at hd
  rw [eq] at hd
  have he := (Submodule.Quotient.mk_eq_zero _).mp (hd.unique (hasDerivAt_const _ _))
  simpa only [zero_smul,ExpChart.product,e.zero,mul_one,e.exp.symm_apply_apply] using he

theorem velocity_gain {t : ℝ} (ht : t ≠ 0) {k : ℕ} {a b : L}
    (h : a-P.dil t b ∈ series C k) (v : L) :
    P.velocity t a (P.dil t v) - P.dil t (e.psi b v) ∈ series C (k+1) := by
  have hh := P.dil_mem t⁻¹ h
  rw [map_sub,P.inv_cancel ht] at hh
  have m := P.dil_mem t (psi_gain hh v)
  rwa [map_sub,← P.velocity_scale,P.cancel ht] at m

end Split

end QINilpotent.PaperI.Scaling
