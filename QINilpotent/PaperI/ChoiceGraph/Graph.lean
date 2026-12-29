module

public import QINilpotent.PaperI.ChoiceLift.Theorem

/-! The derivative stays in the ideal, and the two mixed covariant pairings agree by centrality. -/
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

omit [IsTopologicalGroup G] in
theorem within_derivative (hp : Within N p) (hd : Derivative S e p d) (a : L) :
    Within N (d a) := by
  let k := N.toSubmodule.mkQ
  have he : push k p = 0 := hp.kill (fun x hx =>
    (Submodule.Quotient.mk_eq_zero N.toSubmodule).mpr hx)
  have hz : push k (d a) = 0 := by
    refine LinearMap.ext fun l => ?_
    have der := hd a (l.comp k)
    rw [show p (l.comp k) = 0 from LinearMap.congr_fun he l] at der
    exact HasDerivAt.unique der (Action.HasD.zero a)
  have h := (rep_real (d a)).push k
  rw [hz] at h
  filter_upwards [h.unique real_zero] with ω eq
  exact (Submodule.Quotient.mk_eq_zero N.toSubmodule).mp eq

omit [IsTopologicalGroup G] in
theorem within_cov (hp : Within N p) (hd : Derivative S e p d) (a : L) :
    Within N (cov A p d a) := by
  rw [cov_apply]
  apply (within_derivative hp hd a).add
  filter_upwards [hp,rep_push (bracket H (A a)) p] with ω hw he
  rw [he,bracket_apply]
  exact N.lie_mem hw

include hc hp ht hd hr in
omit [IsTopologicalGroup G] in
theorem mixed_cov (a : L) :
    pair (bracket H) p (cov A t r a) = pair (bracket H) t (cov A p d a) := by
  have he := hc (A a) _ (hp.pair_mem ht)
  rw [pair_lie,skew (bracket H) bracket_skew (push _ p) t] at he
  have hv := ibp (bracket H) (hd a) (hr a)
  rw [skew (bracket H) bracket_skew (d a) t,neg_inj] at hv
  rw [add_comm,← sub_eq_add_neg,sub_eq_zero] at he
  rw [cov_apply,cov_apply,map_add,map_add,hv,he]

end QINilpotent.PaperI.Choices
