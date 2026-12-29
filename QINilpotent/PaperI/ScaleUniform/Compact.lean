module

public import QINilpotent.PaperI.ScaleLimit.Grading

/-! From moving point convergence to uniform estimates on compact sets. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise



theorem compact_eventually {I Y : Type*} [TopologicalSpace Y] {l : Filter I} {K : Set Y}
    (hK : IsCompact K) {R : I → Y → Prop}
    (h : ∀ y ∈ K, ∀ᶠ z : I × Y in l ×ˢ 𝓝 y, R z.1 z.2) : ∀ᶠ i in l, ∀ y ∈ K, R i y := by
  have hh : ∀ᶠ z : I × Y in l ×ˢ 𝓝ˢ K, R z.1 z.2 :=
    hK.mem_prod_nhdsSet_of_forall (s := {z | R z.1 z.2}) h
  exact hh.curry.mono fun _ hi => hi.self_of_nhdsSet

theorem dy_eq (n : ℕ) : dy n = (1/2 : ℝ)^n := by rw [dy,radius_eq,one_div,inv_pow]

theorem dyadic_cover {R : ℝ → Prop}
    (h : ∀ᶠ n in atTop, ∀ s ∈ Icc (1/2:ℝ) 1, R (s * dy n)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), R t := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (dy_pos N)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (one_pos : (0:ℝ) < 1))] with t ht htN ht1
  obtain ⟨n,hs,hh⟩ := exists_nat_pow_near_of_lt_one (show 0 < t from ht)
    (show t < 1 from ht1).le (show (0 : ℝ) < 1/2 by norm_num) (by norm_num)
  rw [← dy_eq,dy_step] at hs
  rw [← dy_eq] at hh
  have hn : N ≤ n := by
    by_contra! hlt
    have le : dy N ≤ dy (n+1) := by
      rw [dy_eq,dy_eq]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
    rw [dy_step] at le
    exact (le.trans hs.le).not_gt htN
  have s : t / dy n ∈ Icc (1/2:ℝ) 1 :=
    ⟨(le_div_iff₀ (dy_pos n)).mpr hs.le,(div_le_one (dy_pos n)).mpr hh⟩
  simpa only [div_mul_cancel₀ _ (dy_pos n).ne'] using hN n hn _ s

end QINilpotent.PaperI.Scaling
