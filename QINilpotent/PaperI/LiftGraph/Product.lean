module

public import QINilpotent.PaperI.LiftGraph.Square

/-! The product rule for a graph vector paired with a weak one-form. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} {c : ℕ} (C : CentralFiltration e c)
variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    (A : L →ₗ[ℝ] H) {p : Values H E} {d : L →ₗ[ℝ] Values H E}
variable [FiniteDimensional ℝ L] [CompleteSpace E] {a b : L} {v : L →ₗ[ℝ] Values H E}
    {t : Values H E} (hS : S.Strong) (law : smoothLaw e)

noncomputable def der (A : L →ₗ[ℝ] H) (e : ExpChart G L) (a b : L) :=
  differential (fun x => bracket H (A x)) e a b

omit [FiniteDimensional ℝ H] [FiniteDimensional ℝ L] in
theorem der_apply (a b : L) (k : L →ₗ[ℝ] H) :
    der A e a b k = ⁅A a,k b⁆ - ⁅A b,k a⁆ - k (e.ad a b) := rfl

omit [CompleteSpace E] in
theorem pair_lie (x : H) (p q : Values H E) :
    ⁅x,pair (bracket H) p q⁆ =
      pair (bracket H) (push (bracket H x) p) q + pair (bracket H) p (push (bracket H x) q) :=
  equivariant (bracket H) (bracket H x) (bracket H x) (leibniz_lie x) p q

include hS law in
theorem Derivative.product (hp : Derivative S e p d) (hv : Equation S e A v a b t) :
    der A e a b ((pair (bracket H) p).comp v) =
      pair (bracket H) (cov A p d a) (v b) - pair (bracket H) (cov A p d b) (v a) -
        pair (bracket H) p t := by
  have hh := hp.contract A hS law hv
  simp only [twistDefect,map_sub,map_add] at hh
  rw [der_apply,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,pair_lie,pair_lie,
    cov_apply,cov_apply,map_add (pair _),map_add (pair _),LinearMap.add_apply,LinearMap.add_apply]
  rw [show pair (bracket H) p (v (e.ad a b)) = _ from
    sub_eq_iff_eq_add.mp (eq_sub_of_add_eq (sub_eq_iff_eq_add.mp hh.symm))]
  abel

end QINilpotent.PaperI.Mark
