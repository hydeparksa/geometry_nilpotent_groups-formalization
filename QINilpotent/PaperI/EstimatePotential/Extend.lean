module

public import QINilpotent.PaperI.EstimateRapid.Dense

/-! A continuous linear functional from scalar data on a dense subset.
The subset need not be a vector space, which lets us take a single
countable family of tests in the probabilistic application. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

namespace Potential

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [ContinuousSMul ℝ E] [IsTopologicalAddGroup E] [FirstCountableTopology E]
    {S : Set E} {p : E → ℝ}

theorem extend (d : Dense S) (cp : Continuous p) (p0 : p 0 = 0) (f : E → ℝ)
    (bound : ∀ x ∈ S, |f x| ≤ p x)
    (sub : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ p (x-y))
    (add : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, |f x + f y - f z| ≤ p (x+y-z)) :
    ∃ T : E →L[ℝ] ℝ, (∀ x ∈ S, T x = f x) ∧ ∀ x, |T x| ≤ p x := by
  choose s hs lim using fun x => mem_closure_iff_seq_limit.mp (d x)
  have cauchy (x : E) : CauchySeq (fun n => f (s x n)) := by
    have h : Tendsto (fun n : ℕ × ℕ => p (s x n.1 - s x n.2)) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      have t := (cp.tendsto (x-x)).comp
        (((lim x).comp tendsto_fst).sub ((lim x).comp tendsto_snd))
      rw [sub_self,p0] at t
      exact t
    refine Metric.cauchySeq_iff.mpr fun ε he => ?_
    obtain ⟨⟨N,M⟩,hNM⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds he))
    refine ⟨max N M,fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    exact (sub _ (hs x m) _ (hs x n)).trans_lt
      (hNM (m,n) ⟨(le_max_left _ _).trans hm,(le_max_right _ _).trans hn⟩)
  choose T hT using fun x => cauchySeq_tendsto_of_complete (cauchy x)
  have b (x : E) : |T x| ≤ p x :=
    le_of_tendsto_of_tendsto (hT x).abs ((cp.tendsto _).comp (lim x))
      (Eventually.of_forall fun j => bound _ (hs x j))
  have z : T 0 = 0 := by
    have h := b 0
    rwa [p0,abs_nonpos_iff] at h
  have a (x y : E) : T (x+y) = T x + T y := by
    have h := le_of_tendsto_of_tendsto (((hT x).add (hT y)).sub (hT (x+y))).abs
      ((cp.tendsto _).comp (((lim x).add (lim y)).sub (lim (x+y))))
      (Eventually.of_forall fun j => add _ (hs x j) _ (hs y j) _ (hs (x+y) j))
    rw [sub_self,p0,abs_nonpos_iff,sub_eq_zero] at h
    exact h.symm
  let L : E →+ ℝ := ⟨⟨T,z⟩,a⟩
  have cont : Continuous L := by
    apply continuous_of_continuousAt_zero L
    change Tendsto T (𝓝 0) (𝓝 (T 0))
    rw [z]
    apply squeeze_zero_norm (a := p) (fun x => by rw [Real.norm_eq_abs]; exact b x)
    simpa only [p0] using cp.tendsto 0
  refine ⟨L.toRealLinearMap cont,fun x hx => ?_,b⟩
  have h := le_of_tendsto_of_tendsto ((hT x).sub_const (f x)).abs
    ((cp.tendsto _).comp ((lim x).sub_const x))
    (Eventually.of_forall fun j => sub _ (hs x j) x hx)
  rw [sub_self,p0,abs_nonpos_iff,sub_eq_zero] at h
  exact h

end Potential

end QINilpotent.PaperI.Estimates
