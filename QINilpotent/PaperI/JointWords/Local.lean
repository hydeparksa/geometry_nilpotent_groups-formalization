module

public import QINilpotent.PaperI.JointScale.Dyadic
public import QINilpotent.PaperI.WordPower.Dyadic

/-! Locally a bounded word of horizontal segments suffices. By fixing the word, the normalised bounds retain their summability in the scale. -/
@[expose] public section
namespace QINilpotent.PaperI.OneThird
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c} (P : Split C) [FiniteDimensional ℝ L]
    {w : G → ℝ≥0∞ → ℝ} (l : Length ⊤ w) (raw : ∀ X : L, Ray e w X)

open Scaling.Split

include l raw

theorem estimate_word {f : ℝ × L → L} (h : P.Word f) (z : L) :
    ∃ A, ScaleCost A ∧ ∀ᶠ u in 𝓝 z, ∀ n : ℕ,
      ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ →
        w (P.atScale n (f (dy n,u))) p ≤ (2:ℝ)^((n:ℝ)/3) * A n p := by
  induction h with
  | @ray x v hv =>
    have he : |v z| < |v z| + 1 := lt_add_one _
    obtain ⟨A,hA,hb⟩ := raw (P.pr 0 x) (|v z| + 1) (by positivity)
    refine ⟨A,hA,?_⟩
    filter_upwards [(hv.continuous.abs.tendsto z).eventually (gt_mem_nhds he)] with u hu n p hp ht
    have hpos := radius_pos n
    rw [atScale,Cocycle.arg,map_smul,P.dil_pr,zero_add,pow_one,dy,inv_inv,smul_smul]
    exact hb n (v u * radius n) (by
      rw [abs_mul,abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_right (le_of_lt hu) hpos.le) p hp ht
  | join _ _ ih ik =>
    obtain ⟨A,hA,ha⟩ := ih
    obtain ⟨B,hB,hb⟩ := ik
    refine ⟨_,hA.add hB,?_⟩
    filter_upwards [ha,hb] with u hu hv n p hp ht
    rw [atScale,Cocycle.arg_prod P (dy_pos _).ne',mul_add]
    exact (l.mul (Subgroup.mem_top _) (Subgroup.mem_top _) _ hp ht).trans
      (add_le_add (hu n p hp ht) (hv n p hp ht))

theorem estimate_local :
    ∃ A, ScaleCost A ∧ ∀ᶠ z : ℕ × L in atTop ×ˢ 𝓝 0,
      ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ →
        w (P.atScale z.1 z.2) p ≤ (2:ℝ)^((z.1:ℝ)/3) * A z.1 p := by
  obtain ⟨f,hf,η,he⟩ := P.local_word
  obtain ⟨A,hA,hh⟩ := estimate_word P l raw hf (η 0)
  have hc := he.self_of_nhds.1
  have t : Tendsto (fun z : ℕ × L => (dy z.1,z.2)) (atTop ×ˢ 𝓝 0) (𝓝 (0 : ℝ × L)) :=
    (dy_small.comp tendsto_fst).prodMk_nhds tendsto_snd
  refine ⟨A,hA,?_⟩
  filter_upwards [t.eventually he,(hc.tendsto.comp t).eventually hh] with z hz hu
  have h := hu z.1
  simp only [Function.comp_def] at h
  rwa [hz.2] at h

end QINilpotent.PaperI.OneThird
