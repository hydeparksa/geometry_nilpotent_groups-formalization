module

public import QINilpotent.PaperII.PowerSum.Pattern

/-! At a typical point of the disc every equality of two
specified holomorphic functions is an identity. Apply this
simultaneously to all finite lists and all exponents. -/
@[expose] public section
namespace QINilpotent.PaperII.PowerSum
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible
open QINilpotent.PaperII.Fibres ChartPolynomial FiniteType
open QINilpotent.PaperII.Moments
open PlaneCR

variable {ι : Type*} {j : ι} {b : ι → ℂ → ℂ} {m : ℕ → ℂ → ℂ} {n : ℂ → ℂ} {R : ℝ}

theorem identity {f g : ℂ → ℂ} (h : AnalyticOnNhd ℂ f (ball 0 R))
    (k : AnalyticOnNhd ℂ g (ball 0 R)) :
    ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) R), f z = g z → EqOn f g (ball 0 R) := by
  by_cases a : EqOn f g (ball 0 R)
  · exact ae_of_all _ fun _ _ => a
  apply ae_restrict_le_codiscreteWithin measurableSet_ball
  rw [mem_codiscreteWithin]
  intro x hx
  rw [disjoint_principal_right]
  have u : ∀ᶠ z in 𝓝[≠] x, f z ≠ g z := by
    by_contra v
    exact a (h.eqOn_of_preconnected_of_frequently_eq k (convex_ball (0:ℂ) R).isPreconnected hx v)
  exact mem_of_superset u fun z d t => t.2 fun p => (d p).elim

theorem Pattern.analytic (q : Pattern ι) (h : ∀ i, AnalyticOnNhd ℂ (b i) (ball 0 R)) (k : ℕ) :
    AnalyticOnNhd ℂ (fun z => q.moment (fun i => b i z) k) (ball 0 R) := by
  unfold moment
  exact Finset.analyticOnNhd_fun_sum _ fun i _ =>
    ((h (q.indices i)).pow k).mul (fun _ _ => analyticAt_const)

theorem constant [Countable ι] (r : 0 < R)
    (a : ∀ i, AnalyticOnNhd ℂ (b i) (ball 0 R))
    (f : ∀ k, AnalyticOnNhd ℂ (m k) (ball 0 R))
    (h : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) R),
      Matches (fun i => b i z) j (fun k => m k z) (n z)) :
    ∃ c, ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) R), n z = c := by
  have t : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) R), ∀ q : Pattern ι, ∀ k,
      m k z = q.moment (fun i => b i z) k →
        EqOn (m k) (fun w => q.moment (fun i => b i w) k) (ball 0 R) :=
    ae_all_iff.mpr fun q => ae_all_iff.mpr fun k => identity (f k) (q.analytic a k)
  have : NeZero (volume.restrict (ball (0 : ℂ) R)) :=
    ⟨mt Measure.restrict_eq_zero.mp (isOpen_ball.measure_ne_zero _ ⟨_,mem_ball_self r⟩)⟩
  obtain ⟨w,⟨d,q,g,v⟩,s⟩ := (h.and t).exists
  refine ⟨n w,?_⟩
  filter_upwards [h,ae_restrict_mem measurableSet_ball] with z u hz
  obtain ⟨e,p,l,o⟩ := u
  rw [o,v,← q.same_mass e d]
  exact p.determine q fun k => (l k).symm.trans (s q k (g k) hz)

end QINilpotent.PaperII.PowerSum
