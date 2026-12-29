module

public import QINilpotent.PaperI.TransportPositive.Fixed
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Compactness of the convex hull of a compact set in finite dimensions, by Carathéodory's theorem. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

theorem compact_hull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  let _ := isCompact_iff_compactSpace.mp hs
  let weights (n : ℕ) := Set.Icc (0 : Fin n → ℝ) 1 ∩ {w | ∑ i, w i = 1}
  have hwc (n : ℕ) : IsCompact (weights n) :=
    isCompact_Icc.inter_right (isClosed_eq (continuous_finsetSum _
      (fun i _ => continuous_apply i)) continuous_const)
  let f (n : ℕ) (u : weights n × (Fin n → s)) : E :=
    ∑ i, u.1.val i • (u.2 i).val
  have hc (n : ℕ) : Continuous (f n) := by
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_fst)).smul
        (continuous_subtypeVal.comp ((continuous_apply i).comp continuous_snd))
  suffices eq : convexHull ℝ s = ⋃ n ∈ Set.Iic (finrank ℝ E + 1), Set.range (f n) by
    rw [eq]
    refine (Set.finite_Iic _).isCompact_biUnion fun n _ => ?_
    let _ := isCompact_iff_compactSpace.mp (hwc n)
    exact isCompact_range (hc n)
  ext x
  constructor
  · intro hx
    obtain ⟨ι,inst,z,w,hz,hi,hw,one,eq⟩ := eq_pos_convex_span_of_mem_convexHull hx
    let e := (Fintype.equivFin ι).symm
    have le : Fintype.card ι ≤ finrank ℝ E + 1 :=
      hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) _)
    have m : (w ∘ e) ∈ weights (Fintype.card ι) := by
      refine ⟨⟨fun i => (hw _).le,fun i => ?_⟩,(Fintype.sum_equiv e _ _ fun _ => rfl).trans one⟩
      exact (Finset.single_le_sum (f := w) (fun j _ => (hw j).le)
        (Finset.mem_univ (e i))).trans_eq one
    refine Set.mem_iUnion₂.mpr ⟨_,le,(⟨_,m⟩,fun i => ⟨z (e i),hz (Set.mem_range_self _)⟩),?_⟩
    exact (Fintype.sum_equiv e _ _ fun _ => rfl).trans eq
  · intro hx
    obtain ⟨n,_,⟨v,y⟩,rfl⟩ := Set.mem_iUnion₂.mp hx
    exact mem_convexHull_of_exists_fintype v.val (fun i => (y i).val)
      v.property.1.1 v.property.2 (fun i => (y i).property) rfl

end QINilpotent.PaperI.Transport
