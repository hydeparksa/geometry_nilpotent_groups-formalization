module

public import QINilpotent.PaperI.TransportForms.Action

/-! A linear section of the quotient by the radical. The passive forms always descend, other forms descend once the first use of transport has been made. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}

abbrev Model (T : Triple U ℝ) := Fin (finrank ℝ (U ⧸ radical T)) → ℝ

structure Representatives (T : Triple U ℝ) (E : Type*) [AddCommGroup E] [Module ℝ E] where
  p : U →ₗ[ℝ] E
  s : E →ₗ[ℝ] U
  zero : ∀ u, p u = 0 ↔ u ∈ radical T
  inv : ∀ x, p (s x) = x

theorem representatives (T : Triple U ℝ) [FiniteDimensional ℝ U] :
    Nonempty (Representatives T (Model T)) := by
  let e := (Module.finBasis ℝ (U ⧸ radical T)).equivFun
  let p := e.toLinearMap.comp (radical T).mkQ
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr
    (e.surjective.comp (radical T).mkQ_surjective))
  refine ⟨p,s,fun v => ?_,fun x => LinearMap.congr_fun hs x⟩
  exact e.map_eq_zero_iff.trans (Submodule.Quotient.mk_eq_zero _)

namespace Representatives
variable {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Representatives T E)

theorem diff (x : U) : x - P.s (P.p x) ∈ radical T := by
  rw [← P.zero,map_sub,P.inv,sub_self]

theorem survives {x : E} (hx : x ≠ 0) : P.s x ∉ radical T :=
  fun h => hx ((P.inv _).symm.trans ((P.zero _).mpr h))

theorem passive {d : U} (hd : d ∈ T.first) (x y : U) :
    T.T x y d = T.T (P.s (P.p x)) (P.s (P.p y)) d := by
  have a := passive_left hd (P.diff x) y
  have b := passive_right hd (P.diff y) (P.s (P.p x))
  simp only [map_sub,LinearMap.sub_apply,sub_eq_zero] at a b
  exact a.trans b

theorem full (h : Reduced T) {r : U} (hr : r ∈ radical T) (x y : U) :
    T.T x y r = T.T (P.s (P.p x)) (P.s (P.p y)) r := by
  have a := h _ (P.diff x) y _ hr
  have b := h.lrr (P.s (P.p x)) (P.diff y) hr
  simp only [map_sub,LinearMap.sub_apply,sub_eq_zero] at a b
  exact a.trans b

end Representatives

end QINilpotent.PaperI.Transport
