module

public import QINilpotent.PaperI.ChoiceGraph.Graph

/-! The horizontal correction is independent of the lift of the cut primitive in the first derivative graph space. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace
open Mark

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
variable {N : LieIdeal ℝ H} {p t : Values H (Hilbert μ)}
    {A : L →ₗ[ℝ] H} {d r v : L →ₗ[ℝ] Values H (Hilbert μ)} {M : Space S}
    (hc : Central N) (hp : Within N p) (ht : Within (second N) t)
    (hd : Derivative S e p d) (hr : Derivative S e t r)
variable (support : cut M t = t) (error : ∀ a, Within (second N) (cut M (v a) - cov A p d a))

include hc ht support error in
omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem mixed_error (a : L) : pair (bracket H) t (v a) = pair (bracket H) t (cov A p d a) := by
  have he := hc.pair_zero ht (error a)
  rwa [map_sub,cut_remove _ support,sub_eq_zero] at he

include hc hp ht hd hr support error in
omit [IsTopologicalGroup G] in
theorem independent :
    corr A (p+t) (d+r) v = corr A p d v := by
  apply LinearMap.ext
  intro a
  have ha : cov A (p+t) (d+r) a = cov A p d a + cov A t r a := by
    rw [cov_apply,cov_apply,cov_apply,LinearMap.add_apply,map_add]
    abel
  rw [corr_apply,corr_apply,ha,map_add (pair _),LinearMap.add_apply,LinearMap.add_apply,
    map_add,map_add,hc.pair_zero ht (within_cov ht hr a),mixed_error hc ht support error,
    mixed_cov hc hp ht hd hr,add_zero]
  match_scalars <;> ring

omit [IsTopologicalGroup G] in
theorem independent_lift {q : Values H (Hilbert μ)} {b : L →ₗ[ℝ] Values H (Hilbert μ)}
    (hc : Central N) (hp : Within N p) (hd : Derivative S e p d)
    (hp' : cut M p = p) (error : ∀ a, Within (second N) (cut M (v a) - cov A p d a))
    (hq : Within (second N) (q-p)) (hb : Derivative S e q b) (hq' : cut M q = q) :
    corr A q b v = corr A p d v := by
  have hr : Derivative S e (q-p) (b-d) := fun a l => (hb a l).sub (hd a l)
  have he := independent hc hp hq hd hr (M := M) (by rw [map_sub,hq',hp']) error
  rwa [add_sub_cancel,add_sub_cancel] at he

end QINilpotent.PaperI.Choices
