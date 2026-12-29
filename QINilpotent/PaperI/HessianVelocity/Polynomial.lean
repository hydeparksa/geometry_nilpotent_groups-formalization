module

public import QINilpotent.PaperI.HessianVelocity.Step

/-! The correction is polynomial in the frozen data and the two fresh logarithms. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open scoped ContDiff

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D) (A : M →ₗ[ℝ] M)

noncomputable def stepMap (d : ExpChart H M) (A : M →ₗ[ℝ] M) (r : (M × M) × M × M) :=
  step d r.1.1 r.1.2 r.2.1 r.2.2 (A (r.2.2 - r.2.1))

include Q in
theorem step_poly : PolynomialMap (stepMap d A) := by
  let P := LinearMap.fst ℝ M M
  let R := LinearMap.snd ℝ M M
  have b := PolynomialMap.linear (LinearMap.fst ℝ (M × M) (M × M))
  have a := PolynomialMap.linear (LinearMap.snd ℝ (M × M) (M × M))
  have K := b.map P
  have s := b.map R
  have Y := a.map P
  have Z := a.map R
  have u := (Z.sub Y).map A
  have p := Cocycle.product_poly Q
  have j := p.comp ((p.comp (s.pair Z)).pair (s.add u).neg)
  have he (r : (M × M) × M × M) : stepMap d A r =
      d.product (-r.2.1,d.product (r.1.1,d.product (d.product (r.1.2,r.2.2),
        -(r.1.2 + A (r.2.2 - r.2.1))))) := by
    simp only [stepMap,step,ExpChart.product,d.neg,d.exp.apply_symm_apply]
  unfold stepMap at he
  unfold stepMap
  simp_rw [he]
  exact p.comp (Y.neg.pair (p.comp (K.pair j)))

omit [FiniteDimensional ℝ M] in
include D in
theorem step_map_deriv (K s Y Z : M) :
    HasDerivAt (fun t : ℝ => stepMap d A (((K,s),(0,0)) + t • ((0,0),(Y,Z))))
      (tangent d K s Y Z (A (Z-Y))) 0 := by
  simpa only [stepMap,Prod.smul_mk,Prod.mk_add_mk,zero_add,add_zero,smul_zero,
    ← smul_sub,map_smul] using! step_deriv D K s Y Z (A (Z-Y))

end QINilpotent.PaperI.Powers
