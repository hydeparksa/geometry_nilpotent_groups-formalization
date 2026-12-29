module

public import QINilpotent.PaperI.BoxWeights.Upper

/-! A flag automorphism induces an isomorphism on each weight also after removing the common kernel. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {r s : ℚ} {x : V}

structure FlagIso (A : V ≃ₗ[ℝ] V) : Prop where
  upper : Upper f A.toLinearMap
  inv : Upper f A.symm.toLinearMap
  common : ∀ x, A x ∈ τ.common ↔ x ∈ τ.common

theorem clean_iff : clean f x = 0 ↔ x ∈ τ.common := by
  refine ⟨fun h => ?_,clean_zero f⟩
  simpa only [h,sub_zero] using clean_diff f x

theorem piece_common (s : ℚ) (hx : x ∈ τ.common) : piece f s x ∈ τ.common := by
  rw [piece_layer f s (f.first_le (τ.common_le_first hx))]
  split
  · exact hx
  · exact Submodule.zero_mem _

variable {f} {A : V ≃ₗ[ℝ] V}

theorem FlagIso.piece_inverse (h : FlagIso f A) (hx : x ∈ f.layer s) :
    piece f s (A.symm (piece f s (A x))) = x := by
  have t := h.inv.project (h.upper.on_layer hx)
  change piece f s (A.symm (piece f s (A x))) = piece f s (A.symm (A x)) at t
  rwa [A.symm_apply_apply,piece_self f hx] at t

theorem FlagIso.piece_kernel (h : FlagIso f A) (hx : x ∈ f.layer s) :
    clean f (piece f s (A x)) = 0 ↔ x ∈ τ.common := by
  rw [clean_iff]
  refine ⟨fun k => ?_,fun k => piece_common f s ((h.common _).mpr k)⟩
  have ht := (h.common (A.symm (piece f s (A x)))).mp (by rwa [A.apply_symm_apply])
  simpa only [h.piece_inverse hx] using piece_common f s ht

end QINilpotent.PaperI.Geometry
