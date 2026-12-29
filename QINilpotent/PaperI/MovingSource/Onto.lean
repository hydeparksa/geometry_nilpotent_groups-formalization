module

public import QINilpotent.PaperI.MovingSlope.Hull

/-! The source lifts of letters generate the entire source, including its non-graded layers. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)

variable {P Q} (Φ : Identification P Q)
    {n : ℕ} (W : Free.Model (letters Q) n) (hc : c ≤ n)

theorem letter_reading (x : L) : letter Φ (reading Φ x) = P.pr 0 x := by
  apply Φ.map.injective
  change Φ.map (Φ.map.symm (Q.pr 0 (Φ.map x))) = _
  rw [Φ.map.apply_symm_apply,Φ.first]

noncomputable abbrev sourceMap := W.hom C hc (letter Φ)

theorem source_cont : Continuous (sourceMap Φ W hc) := W.cont _ _ _

theorem source_onto : Function.Surjective (sourceMap Φ W hc) := by
  let _ := ExpChart.lieRing C.smooth
  let _ := ExpChart.lieAlgebra C.smooth
  let _ : LieModule.IsNilpotent L L := nilpotence C
  let A := W.linear C hc (letter Φ)
  let N : LieSubalgebra ℝ L := {
    toSubmodule := LinearMap.range A.toLinearMap
    lie_mem' := by
      rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
      exact ⟨W.e.ad x y,W.linear_ad _ _ _ x y⟩ }
  have top : ∀ x : L, x ∈ N := by
    apply generate
    intro x
    refine Submodule.mem_sup.mpr ⟨P.pr 0 x,⟨W.i (reading Φ x),?_⟩,
      x - P.pr 0 x,?_,add_sub_cancel _ _⟩
    · exact (W.linear_lift _ _ _ _).trans (letter_reading Φ x)
    · apply (P.mem_iff 1 _).mpr
      intro i hi
      have : i = 0 := by omega
      rw [this,map_sub,P.pr_pr,sub_self]
  intro y
  obtain ⟨x,rfl⟩ := e.exp.surjective y
  obtain ⟨z,hz⟩ := top x
  exact ⟨W.e.exp z,(W.exp_linear C hc (letter Φ) z).symm.trans (congrArg e.exp hz)⟩

end QINilpotent.PaperI.Moving
