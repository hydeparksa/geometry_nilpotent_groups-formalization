module

public import QINilpotent.PaperI.ExamplePacket.Columns

/-! The packet estimates in the probability Hilbert space. Translating by a central half-turn fixes the old sum and suppresses the linear term in the new velocity. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal

open Examples.Lattice (Ω)
open scoped RealInnerProductSpace

namespace Law
variable {P : Schedule} (L : Law P)

variable {C K : ℝ} (b : Bounds C) (hK : 1 ≤ K) (h : ∀ s i, ‖P.J s i 1‖ ≤ K)
    {l m : Dual ℝ Plane} (hl : Row l) (hm : Row m)


include b hl in
theorem total_bound (i : ℕ) : ‖L.total i l‖ ≤ C * root i := by
  refine scalar_norm (mul_nonneg b.pos.le (root_pos _).le) ?_
  filter_upwards [L.total_ae i l] with s h
  rw [h]
  exact (hl _).trans (P.total b _ _)

include b hl in
theorem compare (i : ℕ) : ‖L.d i l - L.d₀ i l‖ ≤ C + D.B*(C+C^2) := by
  have hc := b.pos
  have hp := D.B_pos
  refine scalar_norm (by positivity) ?_
  filter_upwards [Lp.coeFn_sub (L.d i l) (L.d₀ i l),L.d_ae i l,L.d₀_ae i l] with s a c d
  rw [a,Pi.sub_apply,c,d,← map_sub]
  exact (hl _).trans (P.compare b _ _)

include hK h hl in
theorem rate_bound (i : ℕ) (v : V) :
    ‖L.p i v l‖ ≤ D.B * K * ‖v‖ * P.t i := by
  have ht := P.nonneg i
  have hd := D.B_pos
  refine scalar_norm (by positivity) ?_
  filter_upwards [L.p_ae i v l] with s a
  rw [a]
  exact (hl _).trans (P.rate_bound h _ _ _)

include hl in
theorem frozen_bound (i : ℕ) (v : V) : ‖L.p₀ i v l‖ ≤ D.B * ‖v‖ * P.t i := by
  have ht := P.nonneg i
  have hd := D.B_pos
  refine scalar_norm (by positivity) ?_
  filter_upwards [L.p₀_ae i v l] with s a
  rw [a]
  exact (hl _).trans (P.frozen_bound _ _ _)

theorem old (i : ℕ) (l : Dual ℝ Plane) :
    L.T.S.T (half i) (L.total i l) = L.total i l := by
  rw [total,map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  apply Lp.ext
  refine (L.T.translate (L.d_ae k l) _).trans ?_
  simp only [L.shift,P.old_packet (Finset.mem_range.mp hk)]
  exact (L.d_ae _ _).symm

include b hK h hl in
theorem even (i : ℕ) (v : V) :
    ‖L.T.S.T (half i) (L.p i v l) + L.p i v l‖ ≤ 2 * C * K * ‖v‖ * (P.t i)^2 := by
  have hc := b.pos
  refine scalar_norm (by positivity) ?_
  filter_upwards [Lp.coeFn_add (L.T.S.T (half i) (L.p i v l)) (L.p i v l),
    L.T.translate (L.p_ae i v l) (half i),L.p_ae i v l] with s a c d
  rw [a,Pi.add_apply,c,d,L.shift,← map_add]
  exact (hl _).trans (P.even_rate b h _ _ _)

end Law

end QINilpotent.PaperI.Examples.Pulse
