module

public import QINilpotent.PaperI.FlagLimit.Kernels

/-! The weight spaces form an internal direct sum. The upper spaces are exactly the indicated partial sums. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set
open Filter Topology

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {ι : Type*} {t : Triple V Z}
namespace Frame
variable (f : Frame t ι)

theorem supported {r : ℚ} (h : f.layer r ≠ ⊥) : r ∈ Set.range f.w := by
  by_contra n
  apply h
  have a : {i | f.w i = r} = ∅ := by
    ext i
    exact iff_of_false (fun k => n ⟨i,k⟩) (notMem_empty _)
  simp [layer,a]

theorem levels_independent : iSupIndep f.layer := by
  rw [iSupIndep_def]
  intro r
  apply Submodule.disjoint_def.mpr
  intro x a b
  apply f.e.repr.injective
  ext i
  rw [map_zero,zero_apply]
  by_contra n
  have u := f.layer_mem.mp a i n
  suffices (⨆ s, ⨆ (_ : s ≠ r), f.layer s) ≤ (f.e.coord i).ker from n (this b)
  refine iSup_le fun s => iSup_le fun h => ?_
  intro y m
  change f.e.repr y i = 0
  by_contra e
  exact h ((f.layer_mem.mp m i e).symm.trans u)

theorem splitting : DirectSum.IsInternal f.layer := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top f.levels_independent
  apply top_unique
  rw [← f.e.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact (le_iSup f.layer (f.w i)) (f.in_layer rfl)

theorem high_eq (r : ℚ) : f.high r = ⨆ s ≥ r, f.layer s := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,h,rfl⟩
    exact (le_iSup₂ (f := fun s (_ : r ≤ s) => f.layer s) (f.w i) h) (f.in_layer rfl)
  · refine iSup_le fun s => iSup_le fun h => ?_
    apply Submodule.span_mono
    exact Set.image_mono fun i m => h.trans (show f.w i = s from m).ge

theorem high_mem {x : V} {r : ℚ} : x ∈ f.high r ↔
    ∀ i, f.e.repr x i ≠ 0 → r ≤ f.w i := by
  rw [high,Basis.mem_span_image]
  exact ⟨fun h i n => h (Finsupp.mem_support_iff.mpr n),
    fun h i n => h i (Finsupp.mem_support_iff.mp n)⟩

end Frame

end QINilpotent.PaperI.Flag
