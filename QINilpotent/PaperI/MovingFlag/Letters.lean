module

public import QINilpotent.PaperI.MovingFlag.Extension

/-! The first layer as a full leaf and the chosen source lifts. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)

attribute [local instance] gradedMetric graded_left
  Submodule.isClosed_of_finiteDimensional homogeneousQuotient isometric_quotient

noncomputable abbrev letters : Submodule ℝ (Q.Layer 0) := ⊤

noncomputable def pack : Q.Layer 0 ≃ₗ[ℝ] letters Q :=
  Submodule.topEquiv.symm

omit [FiniteDimensional ℝ M] in
theorem pack_val (x : Q.Layer 0) : (pack Q x).val = x := rfl

theorem packed_common {n : ℕ} (W : Free.Model (letters Q) n) (le : m ≤ n) (u : letters Q) :
    u ∈ (extension Q W le).stratified.tensor.common ↔
      u.val ∈ (graded Q).stratified.tensor.common := by
  constructor
  · intro h x y
    exact (detects_ordinary Q W le (pack Q x) (pack Q y) u).mp (h _ _)
  · intro h x y
    exact (detects_ordinary Q W le x y u).mpr (h _ _)

variable {P Q} (Φ : Identification P Q)

noncomputable def letter : letters Q →ₗ[ℝ] L :=
  Φ.map.symm.toLinearMap.comp ((Q.Layer 0).subtype.comp (letters Q).subtype)

noncomputable def reading : L →ₗ[ℝ] letters Q :=
  (pack Q).toLinearMap.comp ((Q.project 0).comp Φ.map.toLinearMap)

theorem letter_first (u : letters Q) :
    Φ.map (P.pr 0 (letter Φ u)) = u.val.val := by
  rw [← Φ.first]
  change Q.pr 0 (Φ.map (Φ.map.symm u.val.val)) = _
  rw [Φ.map.apply_symm_apply,Q.fix_layer]

theorem reading_letter (u : letters Q) : reading Φ (letter Φ u) = u := by
  apply Subtype.ext
  apply Subtype.ext
  exact (Φ.first _).trans (letter_first Φ u)

theorem marked_letter {n : ℕ} (W : Free.Model (letters Q) n) (hc : c ≤ n)
    (u : letters Q) :
    Φ.map (P.pr 0 (e.exp.symm (W.hom C hc (letter Φ) (W.H.horizontal.lift u)))) =
      u.val.val := by
  rw [W.hom_lift,e.exp.symm_apply_apply,letter_first]

end QINilpotent.PaperI.Moving
