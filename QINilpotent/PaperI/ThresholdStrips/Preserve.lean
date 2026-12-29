module

public import QINilpotent.PaperI.ThresholdStrips.Flow

/-! Partitioning according to the number of crossed roofs gives preservation of the restricted product law. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure Filter Topology PaperII PaperII.Weak


namespace Threshold.Strips
open Cuts Mark Examples.Heis
open scoped ENNReal NNReal

namespace Roof
variable {A : Type} [MeasurableSpace A] {μ : Measure A} (D : Roof μ)

noncomputable def piece (t : ℝ) (n : ℤ) := (D.deck^n) ∘ move t

theorem piece_mem (p : A × ℝ) (n : ℤ) (t : ℝ) :
    D.piece t n p ∈ D.cell ↔ n = D.index (move t p) := by
  refine ⟨(D.one_crossing (move t p)).choose_spec.2 n,fun h => ?_⟩
  rw [h]
  exact (D.rep (move t p)).property

theorem piece_back (p : A × ℝ) (n : ℤ) (t : ℝ) :
    D.piece (-t) (-n) (D.piece t n p) = p := by
  simp only [piece,Function.comp_apply,D.move_deck,move_add,add_neg_cancel,move_zero,
    ← Equiv.Perm.mul_apply,← zpow_add,neg_add_cancel,zpow_zero,Equiv.Perm.one_apply]

theorem piece_inter (s : Set D.cell) (n : ℤ) (t : ℝ) :
    Subtype.val '' (D.flow t ⁻¹' s) ∩ D.piece t n ⁻¹' D.cell =
      D.piece t n ⁻¹' (Subtype.val '' s ∩ D.piece (-t) (-n) ⁻¹' D.cell) := by
  ext p
  simp only [mem_inter_iff,mem_preimage,D.piece_back]
  constructor
  · rintro ⟨⟨q,hq,rfl⟩,hp⟩
    exact ⟨⟨D.flow t q,hq,D.rep_eq _ hp⟩,q.property⟩
  rintro ⟨⟨q,hq,eq⟩,hp⟩
  have hh : D.piece t n p ∈ D.cell := eq ▸ q.property
  have h : D.flow t ⟨p,hp⟩ = q := Subtype.ext ((D.rep_eq _ hh).trans eq.symm)
  exact ⟨⟨⟨p,hp⟩,show D.flow t ⟨p,hp⟩ ∈ s from h.symm ▸ hq,rfl⟩,hh⟩

variable [IsProbabilityMeasure μ]

theorem piece_mp (t : ℝ) (n : ℤ) :
    MeasurePreserving (D.piece t n) (μ.prod volume) (μ.prod volume) :=
  (D.mp_deck n).comp (mp_move _)

theorem split (t : ℝ) (s : Set D.cell) (hs : MeasurableSet s) :
    D.raw s = ∑' n : ℤ, μ.prod volume (Subtype.val '' s ∩ D.piece t n ⁻¹' D.cell) := by
  rw [D.raw_apply,← measure_iUnion]
  · congr 1
    ext p
    refine ⟨fun hp => mem_iUnion.mpr ⟨_,hp,(D.rep (move t p)).property⟩,fun h => ?_⟩
    obtain ⟨_,h⟩ := mem_iUnion.mp h
    exact h.1
  · intro n m hne
    exact disjoint_left.mpr fun p hp hq => hne
      (((D.piece_mem p n t).mp hp.2).trans ((D.piece_mem p m t).mp hq.2).symm)
  exact fun n => (D.cell_measurable.subtype_image hs).inter
    ((D.piece_mp t n).measurable D.cell_measurable)

theorem flow_mp (t : ℝ) : MeasurePreserving (D.flow t) D.raw D.raw := by
  have hm : Measurable (D.flow t) := D.flow_measurable.of_uncurry_left
  refine ⟨hm,?_⟩
  ext s hs
  rw [Measure.map_apply hm hs,D.split t _ (hm hs),D.split (-t) s hs,
    ← (Equiv.neg ℤ).tsum_eq (fun n => μ.prod volume (Subtype.val '' s ∩
      D.piece (-t) n ⁻¹' D.cell))]
  refine tsum_congr fun n => ?_
  rw [D.piece_inter]
  exact (D.piece_mp t n).measure_preimage
    ((D.cell_measurable.subtype_image hs).inter
      ((D.piece_mp (-t) (-n)).measurable D.cell_measurable)).nullMeasurableSet

end Roof

end Threshold.Strips

end QINilpotent.PaperI
