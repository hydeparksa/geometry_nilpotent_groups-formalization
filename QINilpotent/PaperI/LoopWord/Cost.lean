module

public import QINilpotent.PaperI.LoopComparison.Theorem

/-! Two arm powers give a uniform bound along every word of fixed length, with independent choices of scale. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] {e : ExpChart G L}
    {X Y : L} {N : Submodule ℝ L} {J : Subgroup G} {w : G → ℝ≥0∞ → ℝ} {a s t δ : ℝ}
    {n : ℕ} (C : CentralFiltration e n) (m : e.matches J N) (len : Length J w)
variable {A W : Type*} [Group A] [MetricSpace A] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {d : ExpChart A W} {v : Bool → W}
    (r : ℝ → A →* G) (into : ∀ R g, r R g ∈ J)
    (space : ∀ R t : ℝ, r R (d.exp (t • v true)) = e.exp ((t*R^δ) • X))
    (time : ∀ R t : ℝ, r R (d.exp (t • v false)) = e.exp ((t*R^(1-δ)) • Y))
    (hδ : δ ∈ Icc (0:ℝ) 1) (hx : RayPower e w X t) (hy : RayPower e w Y s)
    (ht : δ*t ≤ a) (hs : (1-δ)*s ≤ a)

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem scaled_arm (hx : RayPower e w X t) (hb : 0 ≤ δ) (hu : δ*t ≤ a) :
    ∃ B, Allowance B ∧ ∀ R : ℝ, 1 ≤ R → ∀ v ∈ Icc (-1:ℝ) 1,
      ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → w (e.exp ((v*R^δ) • X)) p ≤ B p * R^a := by
  obtain ⟨B,hB,h⟩ := hx
  refine ⟨B,hB,fun R hR v hv p hp h' => ?_⟩
  have he : |v*R^δ| ≤ R^δ := by
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ R) _)]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _) (abs_le.mpr hv)
  have hh := h _ (Real.one_le_rpow hR hb) _ he _ hp h'
  rw [← Real.rpow_mul (by linarith : 0 ≤ R)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR hu) (hB.nonneg _))

include len into space time hδ hx hy ht hs
omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem word_cost (k : ℕ) :
    ∃ B, Allowance B ∧ ∀ R : ℝ, 1 ≤ R → ∀ g ∈ steps d v ^ k,
      ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → w (r R g) p ≤ B p * R^a := by
  induction k with
  | zero =>
    refine ⟨_,.const 0 le_rfl,fun _ _ g hg p hp ht => ?_⟩
    rw [pow_zero,Set.mem_one] at hg
    simp [hg,len.one p hp ht]
  | succ k ih =>
    obtain ⟨B,hB,h⟩ := ih
    obtain ⟨D,hD,dh⟩ := scaled_arm hx hδ.1 ht
    obtain ⟨E,hE,eh⟩ := scaled_arm hy (sub_nonneg.mpr hδ.2) hs
    refine ⟨_,hB.add (hD.add hE),fun R hR g hg p hp h' => ?_⟩
    rw [pow_succ] at hg
    obtain ⟨x,hx,y,hy,rfl⟩ := hg
    rw [map_mul,add_mul]
    refine (len.mul (into _ x) (into _ y) p hp h').trans
      (add_le_add (h _ hR _ hx _ hp h') ?_)
    have hd := mul_nonneg (hD.nonneg p) (Real.rpow_nonneg (by linarith : 0 ≤ R) a)
    have he := mul_nonneg (hE.nonneg p) (Real.rpow_nonneg (by linarith : 0 ≤ R) a)
    rw [add_mul]
    rcases hy with rfl | hy
    · rw [map_one,len.one p hp h']; exact add_nonneg hd he
    obtain ⟨j,u,hu,rfl⟩ := mem_iUnion.mp hy
    cases j
    · rw [time]
      exact (eh _ hR _ hu p hp h').trans (le_add_of_nonneg_left hd)
    rw [space]
    exact (dh _ hR _ hu p hp h').trans (le_add_of_nonneg_right he)

end QINilpotent.PaperI.Loops
