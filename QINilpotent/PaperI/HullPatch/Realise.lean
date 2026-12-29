module

public import QINilpotent.PaperI.HullPatch.Atlas
public import QINilpotent.PaperI.HullNet.Powers

/-! Every quasi-isometry with the given constants is smoothed in the same compact family of formulae. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric
open scoped ContDiff

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {L M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}

namespace Grid
variable (N : Grid e) {B : Set G} {R : Set H} {K n : ℕ} {f : G → H}
variable [IsTopologicalGroup G] [IsTopologicalGroup H]

noncomputable def atlas (d : ExpChart H M) (hR : IsCompact R) (n K : ℕ) : Atlas L M where
  count := N.count
  radius := N.radius
  pos := N.pos
  labels := (e.exp.symm '' N.window⁻¹) ×ˢ (d.exp.symm '' R^(K*(n+1)))
  compact := (N.compact.inv.image e.exp.symm.continuous).prod
    ((Window.compact_power hR _).image d.exp.symm.continuous)

variable (d : ExpChart H M) (hR : IsCompact R) (reach : N.window ⊆ B^n)
    (qi : WordQI B R K f)

include qi reach in
theorem label_mem (x : G) {y : G} (hy : y ∈ N.near x) :
    label e d f x y ∈ (N.atlas d hR n K).labels := by
  have hw := ((N.located x y).mp hy).2
  exact ⟨mem_image_of_mem _ (by simpa only [mul_inv_rev,inv_inv] using Set.inv_mem_inv.mpr hw),
    mem_image_of_mem _ (qi.upper _ _ n (reach hw))⟩

variable [LinearOrder G]

include qi reach

theorem realised (x : G) :
    ∃ p : (N.atlas d hR n K).Param, ∀ t : L, ‖t‖ ≤ N.radius →
      d.exp.symm ((f x)⁻¹ * N.interpolate d f (x * e.exp t)) = chart e d p.2.val t := by
  have len : (N.order x).length ≤ N.count := by
    rw [order,Finset.length_sort]
    exact N.card x
  let i : Fin (N.count + 1) := ⟨_,Nat.lt_succ_of_le len⟩
  let u := (label e d f x) ∘ (N.order x).get
  have mem : u ∈ (N.atlas d hR n K).params i := by
    intro j
    exact N.label_mem d hR reach qi x ((Finset.mem_sort _).mp ((N.order x).get_mem j))
  refine ⟨⟨i,u,mem⟩,fun t ht => ?_⟩
  rw [N.on_chart d f x ht (f x)]
  exact (chart_eq e d f x (N.order x) t).symm

theorem all_sites (x : G) :
    ∃ p : (N.atlas d hR n K).Param,
      (f x)⁻¹ * N.interpolate d f x = d.exp (Atlas.offset e d p) ∧
      ∀ t : L, ‖t‖ ≤ N.radius →
        d.exp.symm ((N.interpolate d f x)⁻¹ * N.interpolate d f (x * e.exp t)) =
          Atlas.value e d p t := by
  obtain ⟨p,hp⟩ := N.realised d hR reach qi x
  have hd := hp 0 (by rw [norm_zero]; exact N.pos.le)
  rw [e.zero,mul_one] at hd
  refine ⟨p,(d.exp.symm_apply_eq.mp hd),fun t ht => ?_⟩
  rw [Atlas.value,centred,← hd,← hp t ht,ExpChart.product,d.neg]
  simp only [d.exp.apply_symm_apply,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]

theorem fits :
    (N.atlas d hR n K).Fits e d (N.interpolate d f) := by
  intro x
  obtain ⟨p,_,hh⟩ := N.all_sites d hR reach qi x
  exact ⟨p,hh⟩

end Grid

end QINilpotent.PaperI.Hull
