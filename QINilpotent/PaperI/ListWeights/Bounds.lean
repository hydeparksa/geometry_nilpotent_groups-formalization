module

public import QINilpotent.PaperI.ListWeights.Compact

/-! A single larger average controls both the translates of a kernel and
their variation, uniformly in the family. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G}
variable {D ρ R N : ℝ} {f k : C_c(G, ℝ)}

variable [FiniteDimensional ℝ L] [MeasurableSpace G] {ν : Measure G} [IsTopologicalGroup G]

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] [MeasurableSpace G] in
theorem Shrinks.box (h : Shrinks σ e D ρ) (hr : 0 ≤ R) {i j : ℤ} (ij : i ≤ j)
    {g : G} (hg : g ∈ disc e R) :
    ‖e.exp.symm (σ.act (i-j) g)‖ ≤ D * decay ρ i j * R ∧ σ.act (i-j) g ∈ disc e (D*R) := by
  have b := (h.bound i j ij g).trans (mul_le_mul_of_nonneg_left (mem_disc.mp hg)
    (mul_nonneg h.nonneg (decay_nonneg h.ratio i j)))
  refine ⟨b,b.trans (mul_le_mul_of_nonneg_right ?_ hr)⟩
  exact mul_le_of_le_one_right h.nonneg (pow_le_one₀ h.ratio h.small.le)

theorem Bubble.cover (b : Bubble e ν k) (h : Shrinks σ e D ρ) (B : ℝ) :
    ∃ d : ℤ, ∃ a : ℝ, 0 < a ∧ ∀ g ∈ disc e B, a ≤ σ.expand e d k g := by
  obtain ⟨a,ha,low⟩ := b.lower
  have c := ((tendsto_pow_atTop_nhds_zero_of_lt_one h.ratio h.small).const_mul D).mul_const B
  obtain ⟨n,hn⟩ := (c.eventually (gt_mem_nhds (show D * 0 * B < 1 / 2 by norm_num))).exists
  refine ⟨n,σ.factor e n * a,mul_pos (σ.factor_pos e n) ha,fun g hg => ?_⟩
  rw [DyadicLaw.expand_val]
  apply mul_le_mul_of_nonneg_left (low _ ?_) (σ.factor_pos e n).le
  have q := (h.bound 0 n (by omega) g).trans (mul_le_mul_of_nonneg_left (mem_disc.mp hg)
    (mul_nonneg h.nonneg (decay_nonneg h.ratio _ _)))
  simpa only [mem_disc,decay,zero_sub,Int.natAbs_neg,Int.natAbs_natCast] using q.trans
    (by simpa only [decay,zero_sub,Int.natAbs_neg,Int.natAbs_natCast] using hn.le :
       D * decay ρ 0 n * B ≤ 1 / 2)

structure Domination (σ : DyadicLaw G) (e : ExpChart G L) (R N : ℝ) (k : C_c(G, ℝ))
    (d : ℤ) (C W ρ : ℝ) : Prop where
  bounded : 0 ≤ C
  variation : 0 ≤ W
  fixed : ∀ {f}, Regular e R N f → ∀ i j : ℤ, i ≤ j → ∀ g ∈ disc e R, ∀ y : G,
    |f (σ.act (i-j) g * y)| ≤ C * σ.expand e d k y
  diff : ∀ {f}, Regular e R N f → ∀ i j : ℤ, i ≤ j → ∀ g ∈ disc e R, ∀ y : G,
    |f (σ.act (i-j) g * y) - f y| ≤ (W * decay ρ i j) * σ.expand e d k y

theorem Bubble.domination (b : Bubble e ν k) (law : smoothLaw e) (h : Shrinks σ e D ρ)
    (hr : 0 ≤ R) (hn : 0 ≤ N) : ∃ d C W, Domination σ e R N k d C W ρ := by
  obtain ⟨B,_,inc,big⟩ := enlarge_disc e (D*R) R
  obtain ⟨d,a,ha,low⟩ := b.cover h B
  obtain ⟨U,hu,lip⟩ := product_lip law (D*R) B
  have hd := h.nonneg
  have nn (y : G) : 0 ≤ σ.expand e d k y := mul_nonneg (σ.factor_pos e d).le (b.nonneg _)
  let W := N * U * D * R / a
  have hw : 0 ≤ W := by unfold W; positivity
  refine ⟨d,N/a,W,by positivity,hw,?_,?_⟩
  · intro f H i j ij g hg y
    by_cases yy : y ∈ disc e B
    · exact (H.finite _).trans ((div_mul_cancel₀ _ ha.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left (low y yy) (by positivity)))
    rw [H.outside _ (fun h' => yy (big _ (h.box hr ij hg).2 y h')),abs_zero]
    exact mul_nonneg (by positivity) (nn _)
  intro f H i j ij g hg y
  obtain ⟨q,z⟩ := h.box hr ij hg
  have hw' := mul_nonneg hw (decay_nonneg h.ratio i j)
  by_cases yy : y ∈ disc e B
  · calc
      _ ≤ N * ‖e.exp.symm (σ.act (i-j) g * y) - e.exp.symm y‖ := H.lip _ _
      _ ≤ N * (U * (D * decay ρ i j * R)) := mul_le_mul_of_nonneg_left
        ((lip _ z _ yy).trans (mul_le_mul_of_nonneg_left q hu)) hn
      _ = W * decay ρ i j * a := by unfold W; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (low y yy) hw'
  rw [H.outside _ (fun h' => yy (big _ z y h')),H.outside y (fun h' => yy (inc h')),
    sub_zero,abs_zero]
  exact mul_nonneg hw' (nn _)

end QINilpotent.PaperI.Transfer
