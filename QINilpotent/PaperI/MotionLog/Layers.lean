module

public import QINilpotent.PaperI.MotionRay.Transport
public import QINilpotent.Common.BCHThree

/-! The class-two logarithm in one scalar row of the second layer. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {m : ℕ} (D : CentralFiltration d m)
variable {N : Submodule ℝ M} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {p : M →ₗ[ℝ] U} {q : Dual ℝ M} {B : U →ₗ[ℝ] Dual ℝ U}

structure LayerPair (d : ExpChart H M) (N : Submodule ℝ M)
    (p : M →ₗ[ℝ] U) (q : Dual ℝ M) (B : U →ₗ[ℝ] Dual ℝ U) : Prop where
  ideal : d.ideal N
  kill : ∀ z ∈ derived d N, p z = 0
  bracket : ∀ ⦃x⦄, x ∈ N → ∀ ⦃y⦄, y ∈ N → q (d.ad x y) = B (p x) (p y)
  skew : ∀ u v, B u v = -B v u

namespace LayerPair
variable (h : LayerPair d N p q B) {x y : M}
include D h

theorem first (hx : x ∈ N) (hy : y ∈ N) :
    p (d.product (x,y)) = p x + p y := by
  have he := h.kill _ (D.product_mod h.ideal.closedUnder (M := derived d N)
    (fun _ a _ b => Cocycle.ad_derived d a b) hx hy)
  rwa [map_sub,map_add,sub_eq_zero] at he

theorem second (hx : x ∈ N) (hy : y ∈ N) :
    q (d.product (x,y)) = q x + (q y + (1/2 : ℝ) * B (p x) (p y)) := by
  have hk : d.matches (D.subgroup h.ideal.closedUnder) N := D.exp_mem h.ideal.closedUnder
  let l := hk.restrict D.smooth
  let r := (q.comp N.subtype).toContinuousLinearMap
  have ht (a b c : N) : r (l.ad a (l.ad b c)) = 0 := by
    change q (l.ad a (l.ad b c)).val = 0
    rw [hk.restrict_ad D.smooth,h.bracket a.property (l.ad b c).property,hk.restrict_ad D.smooth,
      h.kill _ (Cocycle.ad_derived d b.property c.property),map_zero]
  have he := ExpChart.product_two (hk.restrict_smooth D.smooth) r ht ⟨x,hx⟩ ⟨y,hy⟩ 1
  rw [one_smul,one_smul] at he
  rw [← h.bracket hx hy,← hk.restrict_ad D.smooth (⟨x,hx⟩ : N) (⟨y,hy⟩ : N)]
  exact he

end LayerPair

end QINilpotent.PaperI.Scaling
