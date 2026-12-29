module

public import QINilpotent.PaperI.ExteriorSymbol.Rows
public import QINilpotent.PaperI.ExteriorChain.Relation

/-! Every shifted letter has the required degree and symbol zero when the second frequency vanishes. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open FiniteType ComplexPair Scaling Ordered

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H : Stratified e δ i c} {v : Basis (Fin 3) ℝ V}
    {k d : ℕ} {u f g : Family e μ} {χ : Fin 3 → ℂ} {z : Unit → ℂ} {s t : ℂ}
    [FiniteDimensional ℝ L]

namespace Witness

theorem ad_power (hχ : χ 1 = 0) (h : Witness H v k u χ z d f s) (n : ℕ) :
    Witness H v k u χ z (n+(k+1)+d)
      (D (stratifiedLaw H) ((e.ad (i (v 0)) ^ n) (i (v 1))) f) 0 := by
  induction n generalizing f d s with
  | zero =>
    rw [pow_zero,one_apply_eq_self,zero_add]
    have r := h.prefix_letter 1
    rw [hχ,zero_mul] at r
    exact r
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,D_bracket H]
    have l := (ih h).prefix_letter 0
    have r := ih (h.prefix_letter 0)
    rw [show degrees k 0 = 1 from rfl,show 1+(n+(k+1)+d) = n+1+(k+1)+d by omega,
      mul_zero] at l
    rw [show degrees k 0 = 1 from rfl,show n+(k+1)+(1+d) = n+1+(k+1)+d by omega] at r
    simpa only [sub_zero] using l.sub r

theorem shifted (hχ : χ 1 = 0) (N m : ℕ) (g : ℕ → ℝ) :
    Witness H v k u χ z (m+(k+1+N))
      (correction H (i (v 0)) (fun j => (e.ad (i (v 0)) ^ j) (i (v 1))) N m g u) 0 := by
  apply sum
  intro j hj
  apply smul
  have r := ((unit (H := H) (v := v) (k := k) (u := u) (z := z)).ad_power hχ j).power 0
    (m+(N-j))
  have := Finset.mem_range.mp hj
  rw [show degrees k 0 = 1 from rfl,mul_one,mul_zero,
    show m+(N-j)+(j+(k+1)+0) = m+(k+1+N) by omega] at r
  exact r

theorem mixed (hχ : χ 1 = 0) (N m : ℕ) (g : ℕ → ℝ) :
    Witness H v k u χ z (m+(k+1+N))
      (((letter H v 0) ^ (m+(k+1+N))) u -
        correction H (i (v 0)) (fun j => (e.ad (i (v 0)) ^ j) (i (v 1))) N m g u)
      (χ 0 ^ (m+(k+1+N)) * z ()) := by
  have r := (unit (H := H) (v := v) (k := k) (u := u) (χ := χ) (z := z)).power 0 (m+(k+1+N))
  rw [show degrees k 0 = 1 from rfl,mul_one,add_zero] at r
  simpa only [sub_zero] using r.sub (shifted hχ N m g)

end Witness

end Exterior

end QINilpotent.PaperI
