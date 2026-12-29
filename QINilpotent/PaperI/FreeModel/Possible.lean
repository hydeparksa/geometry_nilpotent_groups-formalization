module

public import QINilpotent.PaperI.FreeModel.Pull

/-! To maximise the dimension over arbitrary charts, it suffices to
consider groups in the smallest universe. Choose linear coordinates
and transport the product along the exponential map. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Free
open Module PaperII
open scoped ContDiff

def possible (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (c n : ℕ) : Prop :=
  ∃ (G L : Type) (_ : Group G) (_ : MetricSpace G) (_ : IsTopologicalGroup G)
    (_ : NormedAddCommGroup L) (_ : NormedSpace ℝ L) (_ : FiniteDimensional ℝ L)
    (e : ExpChart G L) (_ : CentralFiltration e c) (i : V →ₗ[ℝ] L),
    finrank ℝ (algebraSpan e i) = n

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ}

omit [FiniteDimensional ℝ L] in
theorem possible_of_coordinates {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [FiniteDimensional ℝ M] (C : CentralFiltration e c) (i : V →ₗ[ℝ] L) (A : M ≃L[ℝ] L) :
    possible V c (finrank ℝ (algebraSpan e i)) := by
  let t := A.toHomeomorph.trans e.exp
  let _ : Group M := t.toEquiv.group
  let f : M ≃* G := t.toEquiv.mulEquiv
  let _ : IsTopologicalGroup M := Topology.IsInducing.isTopologicalGroup f t.isInducing
  have law : ContDiff ℝ ∞ (fun p : M × M => p.1 * p.2) :=
    A.symm.contDiff.comp (C.smooth.comp (A.prodCongr A).contDiff)
  let d : ExpChart M M := {
    exp := Homeomorph.refl M
    zero := by
      apply f.injective
      rw [map_one]
      change e.exp (A 0) = 1
      rw [map_zero,e.zero]
    line x s r := by
      apply f.injective
      rw [map_mul]
      change e.exp (A ((s+r) • x)) = e.exp (A (s • x)) * e.exp (A (r • x))
      rw [map_smul A,map_smul A,map_smul A,e.line]
    smooth := law.differentiable (by simp) _ }
  have eq (x : M) : d.logHom e f.toMonoidHom t.continuous x = A x :=
    e.exp.symm_apply_apply _
  have br (x y : M) : A (d.ad x y) = e.ad (A x) (A y) := by
    simpa only [eq] using ExpChart.logHom_ad (e := d) law C.smooth
      f.toMonoidHom t.continuous x y
  let j := A.symm.toLinearEquiv.toLinearMap.comp i
  let a := A.toLinearEquiv.toLinearMap
  have send : (algebraSpan d j).map a = algebraSpan e i :=
    map_span a (fun v => A.apply_symm_apply (i v)) br
  refine ⟨M,M,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,d,pull C law a A.injective br,j,?_⟩
  rw [← send]
  exact (Submodule.equivMapOfInjective a A.injective _).finrank_eq

theorem possible_rank (C : CentralFiltration e c) (i : V →ₗ[ℝ] L) :
    possible V c (finrank ℝ (algebraSpan e i)) :=
  possible_of_coordinates C i (finBasis ℝ L).equivFun.toContinuousLinearEquiv.symm

end QINilpotent.PaperI.Geometry.Free
