module

public import QINilpotent.PaperI.ScaleWord.Local

/-! Local sections at arbitrary graded points by taking a fixed small root. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology PaperII
open scoped ContDiff Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c}

namespace Split
variable (P : Split C)
variable [FiniteDimensional ℝ L]

theorem word_near (x : L) : ∃ f, P.Word f ∧ ∃ η : ℝ × L → L, ContinuousAt η (0,x) ∧
    ∀ᶠ p in 𝓝 ((0 : ℝ),x), f (p.1,η p) = p.2 := by
  obtain ⟨f,w,η,h⟩ := P.local_word
  have sm : Tendsto (fun n : ℕ => ((0 : ℝ),(n : ℝ)⁻¹ • x)) atTop (𝓝 (0 : ℝ × L)) := by
    have hh := (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).smul_const x
    rw [zero_smul] at hh
    exact tendsto_const_nhds.prodMk_nhds hh
  obtain ⟨n,hn,hh⟩ := ((eventually_gt_atTop 0).and (sm.eventually h.eventually_nhds)).exists
  let r (p : ℝ × L) := (p.1, (n : ℝ)⁻¹ • p.2)
  have hr : Continuous r := continuous_fst.prodMk (continuous_const.smul continuous_snd)
  have cont : ContinuousAt η (r (0,x)) := hh.self_of_nhds.1
  refine ⟨_,w.repeat_nat n,η ∘ r,cont.comp hr.continuousAt,?_⟩
  have v : ∀ᶠ p in 𝓝 (r (0,x)), ContinuousAt η p ∧ f (p.1,η p) = p.2 :=
    hh
  filter_upwards [(hr.tendsto (0,x)).eventually v] with p hp
  change (n : ℝ) • f ((r p).1,η (r p)) = p.2
  rw [hp.2]
  exact smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn.ne') _

end Split

end QINilpotent.PaperI.Scaling
