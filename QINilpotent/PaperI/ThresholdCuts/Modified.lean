module

public import QINilpotent.PaperI.ThresholdCuts.Retain
public import QINilpotent.PaperI.ThresholdCuts.Exclude

/-! Intersect a sufficiently fine standard cut with the allowed subspace. The new projections solve the same primitive equations and converge strongly. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold.Strips.Law
open Cuts Mark Examples.Heis
open scoped RealInnerProductSpace ENNReal
variable {R : ℕ → ℝ} (L : Law R)

theorem scale_exists (R : ℕ → ℝ) (j : ℕ) :
    ∃ n ≥ j, ∀ i < j, period R i / Real.sin 1 < radius n := by
  have he : ∀ᶠ n in atTop, ∀ i ∈ Finset.range j, period R i / Real.sin 1 < radius n :=
    (eventually_all_finset (Finset.range j)).mpr fun i _ =>
      Frequency.radius_tendsto.eventually (eventually_gt_atTop _)
  obtain ⟨n,hn,h⟩ := ((eventually_ge_atTop j).and he).exists
  exact ⟨n,hn,fun i hi => h i (Finset.mem_range.mpr hi)⟩

noncomputable def scale (R : ℕ → ℝ) (j : ℕ) : ℕ := (scale_exists R j).choose

theorem scale_tendsto (R : ℕ → ℝ) : Tendsto (scale R) atTop atTop :=
  tendsto_atTop_mono (fun j => (scale_exists R j).choose_spec.1) tendsto_id

noncomputable def altered (j : ℕ) : Space L.S :=
  (L.standard (scale R j)).meet (L.allowed j)

theorem sub (j : ℕ) : (L.altered j).W ≤ (L.standard (scale R j)).W := inf_le_left

theorem project (j : ℕ) (u : Hilbert L.μ) :
    (L.altered j).P u = (L.standard (scale R j)).P ((L.allowed j).P u) := by
  let M := L.standard (scale R j)
  let N := L.allowed j
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨M.mem _,L.allowed_maps j _ (N.mem _)⟩
  intro w hw
  change ⟪u - M.P (N.P u),w⟫ = 0
  rw [inner_sub_left,M.symm,M.eq hw.1,N.symm,N.eq hw.2,sub_self]

theorem admissible (j : ℕ) : Admissible e (L.altered j) := by
  have h := L.common.cut (scale R j)
  refine ⟨(L.sub j).trans h.free,fun α hα => ?_⟩
  obtain ⟨p,_,d⟩ := h.solve α hα
  refine ⟨_,(L.altered j).mem p,fun a => ?_⟩
  have hd := (d a).proj (L.altered j)
  rwa [nested (L.sub j)] at hd

variable (ge : ∀ i, 1 ≤ R i) (irr : ∀ i j, i ≠ j → Irrational (R i / R j))
include ge irr

theorem altered_common : Common e L.altered := by
  refine ⟨L.admissible,fun u => ?_⟩
  let N j := L.standard (scale R j)
  have he : Tendsto (fun j => (L.altered j).P u - (N j).P u) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      ?_ (tendsto_iff_norm_sub_tendsto_zero.mp (L.approximates ge irr u)))
    intro j
    rw [L.project,← map_sub]
    exact proj_norm _ _
  have hh : Tendsto (fun j => (N j).P u) atTop (𝓝 (u - (Space.fixed L.S ⊤).P u)) :=
    (L.common.strong u).comp (scale_tendsto R)
  simpa only [sub_add_cancel,zero_add] using he.add hh

theorem retained {i j : ℕ} (h : i < j) : (L.modes i).W ≤ (L.altered j).W :=
  fun _ hu => ⟨L.retain ge _ ((scale_exists R j).choose_spec.2 i h) hu,L.allow ge irr h hu⟩

theorem altered_pair (j k : ℕ) (u v w : Hilbert L.μ)
    (hu : L.S.T (e.exp ((2*Real.pi*R k) • X)) u = u) (d : L.S.HasD e X v w) :
    ⟪(L.altered j).P u,w⟫ = if k < j then ⟪u,w⟫ else 0 := by
  have hm := L.projected_mode k hu
  rw [L.pair _ u d]
  split
  · rename_i h
    rw [Space.eq _ (L.retained ge irr h hm),Space.symm,Space.eq _ (L.derivative_mem d)]
  rename_i h
  have ho : (L.altered j).W ≤ (L.modes k).Wᗮ := inf_le_right.trans (L.exclude (not_lt.mp h))
  rw [(L.altered j).kill (Step.flip ho hm),inner_zero_left]

end Threshold.Strips.Law

end QINilpotent.PaperI
