module

public import QINilpotent.PaperI.TransportFixed.Moments
public import QINilpotent.PaperI.ReturnCost.Tail

/-! Polynomial moment bounds at a dyadic scale. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

variable {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] {S : Action G (Hilbert μ)} {J : Subgroup G} [J.Normal]
    {x y : Hilbert μ}

open Returns
variable {u v : ℕ → Hilbert μ} {a b : ℝ}

def Charge (a : ℝ) (u : ℕ → Hilbert μ) : Prop := Paid .single a u

namespace Charge

theorem paid (h : Charge a u) : Paid .single a u := h

theorem good (h : Charge a u) (n : ℕ) : Good (u n) := h.paid.poly n

theorem congr (h : Charge a u) (e : ∀ n, u n = v n) : Charge a v := funext e ▸ h

theorem add (h : Charge a u) (j : Charge a v) : Charge a (fun n => u n + v n) := by
  obtain ⟨K,hK,d⟩ := h.paid.bounds
  obtain ⟨J,hJ,c⟩ := j.paid.bounds
  exact Paid.of_bounds (hK.add hJ) fun n => ((d n).add (c n)).mono fun _ => by rw [add_mul]

theorem sub (h : Charge a u) (j : Charge a v) : Charge a (fun n => u n - v n) := by
  obtain ⟨K,hK,d⟩ := h.paid.bounds
  obtain ⟨J,hJ,c⟩ := j.paid.bounds
  exact Paid.of_bounds (hK.add hJ) fun n => ((d n).sub (c n)).mono fun _ => by rw [add_mul]

theorem smul (h : Charge a u) (r : ℝ) : Charge a (fun n => r • u n) := h.paid.scale r

theorem fixed (hx : Good x) (ha : 0 ≤ a) : Charge a (fun _ => x) :=
  Paid.of_bounds hx.poly.allowance fun n => hx.bound.mono fun p =>
    le_mul_of_one_le_right (hx.poly.allowance.nonneg p)
      (Real.one_le_rpow (one_le_pow₀ (by norm_num)) ha)

theorem shift (h : Charge a u) (P : Spatial S) (g : G) : Charge a (fun n => S.T g (u n)) := by
  obtain ⟨K,hK,c⟩ := h.paid.bounds
  exact Paid.of_bounds hK fun n =>
    ⟨P.all _ (c n).all,fun p hp ht => (P.size_eq _ _ p).le.trans ((c n).le _ hp ht)⟩

theorem succ (h : Charge a u) : Charge a (fun n => u (n+1)) := by
  obtain ⟨K,hK,c⟩ := h.paid.bounds
  refine Paid.of_bounds (hK.scale (show 0 ≤ (2:ℝ)^a by positivity)) fun n =>
    (c (n+1)).mono fun p => le_of_eq ?_
  rw [length_pow,length_pow,pow_succ]
  ring

theorem product (h : Charge a u) (j : Charge b v) :
    Charge (a+b) (fun n => Areas.product (u n) (v n)) := by
  obtain ⟨K,hK,d⟩ := h.paid.bounds
  obtain ⟨J,hJ,c⟩ := j.paid.bounds
  refine Paid.of_bounds (holder hK hJ) fun n => ((d n).product (c n)).mono fun p => le_of_eq ?_
  rw [Real.rpow_add (by positivity)]
  ring

theorem vanishes (h : Charge a u) (ha : a < 0) : Tendsto u atTop (𝓝 0) := h.paid.vanishes ha

variable [IsProbabilityMeasure μ]

theorem q (h : Charge a u) (P : Spatial S) (J : Subgroup G) [J.Normal] :
    Charge a (fun n => Q S J (u n)) := by
  obtain ⟨K,hK,c⟩ := h.paid.bounds
  exact Paid.of_bounds hK fun n => q_bound P J (c n)

theorem limit (h : Charge a (fun n => u (n+1) - u n)) (ha : a < 0) (h₀ : Good (u 0)) :
    ∃ x, Good x ∧ Tendsto u atTop (𝓝 x) := by
  obtain ⟨x,hx⟩ := h.paid.converges ha
  refine ⟨x,?_,hx⟩
  have b : Good (u 0 - x) := (h.paid.tail ha hx).poly 0
  simpa only [sub_sub_cancel] using h₀.sub b

end Charge

end QINilpotent.PaperI.Transport
