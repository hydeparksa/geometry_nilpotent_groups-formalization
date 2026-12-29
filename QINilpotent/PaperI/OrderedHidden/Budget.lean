module

public import QINilpotent.PaperI.OrderedHidden.Coordinates
public import QINilpotent.PaperI.OrderedPaid.Prices

/-! Three arms in order, over the hidden space, one active lift and its
passive square. The same two prices cover incoming and fresh terms. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Ordered
open Cuts Mark Scaling Areas Transfer Powers Traces Transport Loops
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] {A : Diagonal T ι}
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Fin 3 → L} {m : Fin 3 → U} {u : Dual ℝ U → G → Hilbert μ}
    {t s : ℝ} {j : ι}

namespace Hidden

noncomputable def weights : Fin 3 → ℝ := ![1, 1/2, 3/4]

theorem positive (a : Fin 3) : 0 < weights a := by
  fin_cases a <;> norm_num [weights]

theorem at_most_one (a : Fin 3) : weights a ≤ 1 := by
  fin_cases a <;> norm_num [weights]

structure Trial (A : Diagonal T ι) (e : ExpChart G L) (X : Fin 3 → L)
    (u : Dual ℝ U → G → Hilbert μ) (t s : ℝ) : Prop where
  raw : RawRows e X u
  half : t < 1/2
  nonneg : 0 ≤ s
  third : s < 1/3
  regular : ∀ l, Ray e u (X 1) (A.x l) t
  passive : ∀ a : Fin 3, a ≠ 1 → ∀ l, Ray e u (X a) (A.x l) s
  measured : ∀ a : Fin 3, a ≠ 1 → ∀ l, ∀ b : ℝ, 2/3 < b → Ray e u (X a) (A.p l) b

noncomputable def price (z b : ℝ) : ι ⊕ ι → ℝ := Sum.elim (fun _ => z) (fun _ => b)

namespace Trial

variable (B : Trial A e X u t s)
include B

theorem small : max s (t/2) < 1/3 := max_lt B.third (by linarith [B.half])

theorem fit {b : ℝ} (hb : 2/3 < b) (k : ι ⊕ ι) (a : Fin 3) :
    Ray e u (X a) (A.coordinates.r k) (price (max s (t/2)) b k / weights a) := by
  have pos := positive a
  have len := at_most_one a
  rcases k with l|l
  · change Ray e u (X a) (A.x l) (max s (t/2) / weights a)
    by_cases h : a = 1
    · subst a
      refine (B.regular l).raise ((le_div_iff₀ pos).mpr ?_)
      change t*(1/2) ≤ _
      linarith [le_max_right s (t/2)]
    exact (B.passive a h l).raise ((le_div_iff₀ pos).mpr
      ((mul_le_of_le_one_right B.nonneg len).trans (le_max_left _ _)))
  change Ray e u (X a) (A.p l) (b / weights a)
  by_cases h : a = 1
  · subst a
    refine (B.raw _ _).raise ((le_div_iff₀ pos).mpr ?_)
    change (1:ℝ)*(1/2) ≤ b
    linarith
  exact (B.measured a h l b hb).raise ((le_div_iff₀ pos).mpr
    (mul_le_of_le_one_right (by linarith) len))

end Trial
end Hidden

end Ordered

end QINilpotent.PaperI
