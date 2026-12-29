module

public import QINilpotent.PaperI.TransportCost.Charge
public import QINilpotent.PaperI.TransportFixed.Derivative

/-! Conditional primitives at dyadic scales. Only their size and the derivative error enter the area. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)} {J : Subgroup G} [J.Normal]
    {x y dx dy : Hilbert μ} {X Y : L} (P : Spatial S) (strong : S.Strong) (law : smoothLaw e)
    {u v w d : ℕ → Hilbert μ} {a b : ℝ}

structure Approx (e : ExpChart G L) (S : Action G (Hilbert μ)) (Y : L)
    (x : Hilbert μ) (a : ℝ) (u : ℕ → Hilbert μ) : Prop where
  good : Good x
  size : Charge a u
  error : ∃ d : ℕ → Hilbert μ, Charge (a-1) (fun n => x - d n) ∧ ∀ n, S.HasD e Y (u n) (d n)

namespace Approx

omit [IsProbabilityMeasure μ] [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem succ (h : Approx e S Y x a u) : Approx e S Y x a (fun n => u (n+1)) := by
  obtain ⟨d,k,l⟩ := h.error
  exact ⟨h.good,h.size.succ,fun n => d (n+1),k.succ,fun n => l _⟩

omit [IsProbabilityMeasure μ] [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem difference (h : Approx e S Y x a u) (j : Approx e S Y x a w) :
    ∃ d, Charge (a-1) d ∧ ∀ n, S.HasD e Y (u n - w n) (d n) := by
  obtain ⟨d,k,l⟩ := h.error
  obtain ⟨d',k',l'⟩ := j.error
  refine ⟨fun n => d n - d' n, (k'.sub k).congr fun n => ?_,fun n => (l n).sub (l' n)⟩
  abel

include P strong law

theorem small (mem : ∀ t : ℝ, e.exp (t • Y) ∈ J) (h : Approx e S Y y b v)
    (hu : Charge a u) (hd : Charge (a-1) d) (der : ∀ n, S.HasD e Y (u n) (d n)) :
    Charge (a+b-1) (fun n => Q S J (product (u n) y)) := by
  obtain ⟨r,k,l⟩ := h.error
  have one := (hu.product k).q P J
  have two := (hd.product h.size).q P J
  rw [← add_sub_assoc] at one
  rw [show a-1+b = a+b-1 by ring] at two
  refine (one.sub two).congr fun n => ?_
  have kr : Good (r n) := by simpa only [sub_sub_cancel] using h.good.sub (k.good n)
  have f := ibp P strong law mem (hu.good n).all (hd.good n).all (h.size.good n).all
    kr.all (der n) (l n)
  rw [product_sub (hu.good n).all h.good.all kr.all,map_sub,f,sub_neg_eq_add,add_sub_cancel_right]

theorem compare (mem : ∀ t : ℝ, e.exp (t • Y) ∈ J) (h : Approx e S Y x a u)
    (j : Approx e S Y x a w) (k : Approx e S Y y b v) :
    Charge (a+b-1) (fun n => Q S J (product (u n) y) - Q S J (product (w n) y)) := by
  obtain ⟨d,r,l⟩ := h.difference j
  refine (k.small P strong law mem (h.size.sub j.size) r l).congr fun n => ?_
  rw [product_comm,product_sub k.good.all (h.size.good n).all (j.size.good n).all,map_sub,
    product_comm y,product_comm y]

theorem converges (mem : ∀ t : ℝ, e.exp (t • Y) ∈ J) (h : Approx e S Y x a u)
    (k : Approx e S Y y b v) (lt : a+b < 1) :
    ∃ z, Good z ∧ Tendsto (fun n => Q S J (product (u n) y)) atTop (𝓝 z) :=
  (h.succ.compare P strong law mem h k).limit (sub_neg.mpr lt)
    (((h.size.good 0).product k.good).q P J)

theorem agree (mem : ∀ t : ℝ, e.exp (t • Y) ∈ J) (h : Approx e S Y x a u)
    (j : Approx e S Y x a w) (k : Approx e S Y y b v) (lt : a+b < 1)
    {z : Hilbert μ} (hz : Tendsto (fun n => Q S J (product (u n) y)) atTop (𝓝 z)) :
    Tendsto (fun n => Q S J (product (w n) y)) atTop (𝓝 z) := by
  have t := (j.compare P strong law mem h k).vanishes (sub_neg.mpr lt)
  simpa only [sub_add_cancel,zero_add] using t.add hz

end Approx

end QINilpotent.PaperI.Transport
