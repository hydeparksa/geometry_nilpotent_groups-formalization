module

public import QINilpotent.PaperI.ScaleUniform.Compare

/-! Intrinsic scaling in all finite moments, uniformly on compact sets with the supremum outside the norm. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ExpChart H M}

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace G] [IsTopologicalGroup G] {e : ExpChart G L}
    {m : ℕ} {D : CentralFiltration d m}
    [FiniteDimensional ℝ M] [IsProbabilityMeasure μ]

namespace Cocycle
variable (F : Cocycle μ G d) {c : ℕ} {C : CentralFiltration e c}
    (P : Split C) (Q : Split D)
variable [FiniteDimensional ℝ L]
variable {F P Q} {Φ : L → M} (s : F.Limit P Q Φ)
namespace Limit


include s in
theorem moving {I : Type*} {l : Filter I} {n : I → ℕ} (hn : Tendsto n l atTop)
    {r : I → ℝ} {a : ℝ} (hr : Tendsto r l (𝓝 a)) (ha : a ≠ 0)
    {y : I → L} {x : L} (hy : Tendsto y l (𝓝 x)) (p : ℝ≥0∞) (ht : p ≠ ∞) :
    Tendsto (fun i => lpNorm (fun ω => F.scaled P Q (r i * dy (n i)) (y i) ω - Φ (y i)) p μ)
      l (𝓝 0) := by
  have hh := (s.ratio hn hr ha hy).sub (MomentLimit.deterministic ((s.continuous.tendsto x).comp hy))
  rw [sub_self] at hh
  simpa only [Function.comp_def,sub_zero] using hh.all ht

include s in
theorem uniform {K : Set L} (hK : IsCompact K) (p : ℝ≥0∞) (ht : p ≠ ∞) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ K,
      lpNorm (fun ω => F.scaled P Q t x ω - Φ x) p μ < ε := by
  apply dyadic_cover
  let R (n : ℕ) (z : ℝ × L) :=
    lpNorm (fun ω => F.scaled P Q (z.1 * dy n) z.2 ω - Φ z.2) p μ < ε
  have h : ∀ᶠ n in atTop, ∀ z ∈ Icc (1/2:ℝ) 1 ×ˢ K, R n z := by
    apply compact_eventually (R := R) (isCompact_Icc.prod hK)
    rintro ⟨a,x⟩ ⟨ha,_⟩
    have ne : a ≠ 0 := (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) ha.1).ne'
    have h2 : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ 𝓝 (a,x)) (𝓝 (a,x)) := tendsto_snd
    have hn : Tendsto Prod.fst ((atTop : Filter ℕ) ×ˢ 𝓝 (a,x)) atTop := tendsto_fst
    have hl := s.moving hn h2.fst_nhds ne h2.snd_nhds p ht
    exact hl.eventually (gt_mem_nhds he)
  filter_upwards [h] with n hh a ha x hx
  exact hh (a,x) ⟨ha,hx⟩

end Limit
end Cocycle

end QINilpotent.PaperI.Scaling
