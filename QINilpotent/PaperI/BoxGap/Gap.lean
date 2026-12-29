module

public import QINilpotent.PaperI.BoxWeights.Iso
public import QINilpotent.PaperI.BoxWeights.Error

/-! The positive gap between unequal weights, capped at one half also for the one-level case. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {r s : ℚ} {x : V}
variable [Fintype ι]
variable {d t : ℝ} {A : V →ₗ[ℝ] V}

structure Gap (d : ℝ) : Prop where
  pos : 0 < d
  half : d ≤ 1 / 2
  le : ∀ r ∈ levels f, ∀ s ∈ levels f, r < s → d ≤ (s:ℝ) - (r:ℝ)

theorem gap_exists : ∃ d : ℝ, Gap f d := by
  let R := ((levels f) ×ˢ (levels f)).filter (fun p => p.1 < p.2)
  let S := insert (1/2 : ℝ) (R.image (fun p => (p.2:ℝ) - (p.1:ℝ)))
  have one : (1/2 : ℝ) ∈ S := Finset.mem_insert_self _ _
  have hn : S.Nonempty := ⟨_,one⟩
  refine ⟨S.min' hn,?_,S.min'_le _ one,?_⟩
  · have mem := S.min'_mem hn
    rcases Finset.mem_insert.mp mem with e|h
    · rw [e]; norm_num
    · obtain ⟨p,hp,e⟩ := Finset.mem_image.mp h
      rw [← e]
      exact sub_pos.mpr (Rat.cast_lt.mpr (Finset.mem_filter.mp hp).2)
  · intro r hr s hs h
    apply S.min'_le
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨(r,s),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr,hs⟩,h⟩,rfl⟩)

theorem Gap.ratio {f : Flag.Frame τ ι} (h : Gap f d) (ht : 1 ≤ t)
    (hr : r ∈ levels f) (hs : s ∈ levels f) (hrs : r < s) :
    t^((r:ℝ)-(s:ℝ)) ≤ t^(-d) :=
  Real.rpow_le_rpow_of_exponent_le ht (by linarith [h.le r hr s hs hrs])

end QINilpotent.PaperI.Geometry
