module

public import QINilpotent.PaperI.FirstVelocity.Ambient

/-! The polynomial for a change of gauge and its derivative at a based map. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsTopologicalGroup H] {m : ℕ} {D : CentralFiltration d m} (Q : Split D)

noncomputable def changeLog (d : ExpChart H M) (x : M × M × M) :=
  d.product (d.product (-x.1,x.2.1),x.2.2)

omit [FiniteDimensional ℝ M] [IsTopologicalGroup H] in
theorem change_exp (x y z : M) :
    d.exp (changeLog d (x,y,z)) = (d.exp x)⁻¹ * d.exp y * d.exp z := by
  simp [changeLog,ExpChart.product,d.neg]

omit [FiniteDimensional ℝ M] [IsTopologicalGroup H] in
theorem change_zero (x : M) : changeLog d (x,0,x) = 0 := by
  apply d.exp.injective
  simp [change_exp,d.zero]

include Q in
theorem change_poly : PolynomialMap (changeLog d) := by
  have p := Cocycle.product_poly Q
  have x := PolynomialMap.linear (LinearMap.fst ℝ M (M × M))
  have a := PolynomialMap.linear (LinearMap.snd ℝ M (M × M))
  exact p.comp ((p.comp (x.neg.pair (a.map (LinearMap.fst ℝ M M)))).pair
    (a.map (LinearMap.snd ℝ M M)))

omit [FiniteDimensional ℝ M] in
theorem change_derivative (law : smoothLaw d) (x v y : M) :
    HasDerivAt (fun t : ℝ => changeLog d ((x,0,x) + t • ((0:M),y,v)))
      (gauge d x v y) 0 := by
  let A := d.Ad (d.exp (-x))
  have da : HasDerivAt (fun t : ℝ => A (t • y)) (A y) 0 :=
    A.hasFDerivAt.comp_hasDerivAt 0 (by simpa using (hasDerivAt_id' (0:ℝ)).smul_const y)
  have db : HasDerivAt (fun t : ℝ => d.relative x (x + t • v)) (d.dexp x v) 0 := by
    simpa only [one_smul] using ExpChart.dexp_line law x v 1
  have eq (t : ℝ) : changeLog d ((x,0,x) + t • ((0:M),y,v)) =
      d.product (A (t • y),d.relative x (x + t • v)) := by
    apply d.exp.injective
    simp only [Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero,zero_add,change_exp,
      ExpChart.product,d.exp.apply_symm_apply,A,d.exp_Ad,d.exp_relative,d.neg]
    group
  simp_rw [eq]
  exact d.product_deriv da db (by simp) (by simp [d.relative_self])

end QINilpotent.PaperI.Scaling
