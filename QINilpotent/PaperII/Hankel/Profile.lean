module

public import QINilpotent.PaperII.Hankel.Rank

/-! A countable family of projections suffices. For each
finite fibre at least one projection detects its full size.
The largest nonvanishing leading minor and the signed count
then recover the positive count. -/
@[expose] public section
namespace QINilpotent.PaperII.Hankel
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial
open QINilpotent.PaperII.Fibres Graph PlaneCR Complex
open scoped RealInnerProductSpace InnerProduct

variable {ι : Type*} {m : ι → ℕ → ℂ → ℂ} {n : ℂ → ℂ} {R : ℝ}

def Size (m : ι → ℕ → ℂ) (d : ℕ) : Prop :=
  (∀ a k, minor (m a) k ≠ 0 → k ≤ d) ∧ (∃ a, minor (m a) d ≠ 0)

def Profile (m : ι → ℕ → ℂ) (n : ℂ) : Prop :=
  ∃ (d : ℕ) (k : ℤ), Size m d ∧ (∀ a, m a 0 = k) ∧ 2 * n = d + (k : ℂ)

theorem agree {m l : ι → ℕ → ℂ} {n t : ℂ} (h : Profile m n) (p : Profile l t)
    (b : ∀ a d, minor (m a) d = 0 ↔ minor (l a) d = 0)
    (c : ∀ a (k : ℤ), m a 0 = k → l a 0 = k) : n = t := by
  obtain ⟨d,k,⟨u,i,hi⟩,s,e⟩ := h
  obtain ⟨r,j,⟨v,a,ha⟩,w,f⟩ := p
  have x := le_antisymm (v i d (mt (b _ _).mpr hi)) (u a r (mt (b _ _).mp ha))
  have y : (k : ℂ) = j := (c i k (s i)).symm.trans (w i)
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (e.trans (by rw [x,y,f]))

theorem analytic {f : ℕ → ℂ → ℂ}
    (h : ∀ k, AnalyticOnNhd ℂ (f k) (ball 0 R)) (d : ℕ) :
    AnalyticOnNhd ℂ (fun z => minor (fun k => f k z) d) (ball 0 R) := by
  simp only [minor,Matrix.det_apply',block,Matrix.of_apply]
  refine Finset.analyticOnNhd_fun_sum _ fun σ _ => AnalyticOnNhd.mul (fun _ _ => analyticAt_const) ?_
  exact Finset.analyticOnNhd_fun_prod _ fun i _ => h _

def Typical (m : ι → ℕ → ℂ → ℂ) (R : ℝ) (z : ℂ) : Prop :=
  ∀ a, (∀ d, minor (fun k => m a k z) d = 0 →
    ∀ w ∈ ball (0 : ℂ) R, minor (fun k => m a k w) d = 0) ∧
    ∀ j : ℤ, m a 0 z = j → ∀ w ∈ ball (0 : ℂ) R, m a 0 w = j

theorem typical [Countable ι] (f : ∀ a k, AnalyticOnNhd ℂ (m a k) (ball 0 R)) :
    ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) R), Typical m R z := by
  apply ae_all_iff.mpr
  intro a
  refine Eventually.and (ae_all_iff.mpr fun d => ?_) (ae_all_iff.mpr fun j => ?_)
  · filter_upwards [PowerSum.identity (analytic (f a) d)
      (g := fun _ => 0) (fun _ _ => analyticAt_const)] with z hz h w hw using hz h hw
  filter_upwards [PowerSum.identity (f a 0)
    (g := fun _ => ↑j) (fun _ _ => analyticAt_const)] with z hz h w hw using hz h hw

theorem constant [Countable ι] (r : 0 < R)
    (f : ∀ a k, AnalyticOnNhd ℂ (m a k) (ball 0 R))
    (h : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) R),
      Profile (fun a k => m a k z) (n z)) :
    ∃ c, ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) R), n z = c := by
  have : NeZero (volume.restrict (ball (0 : ℂ) R)) :=
    ⟨mt Measure.restrict_eq_zero.mp (isOpen_ball.measure_ne_zero _ ⟨_,mem_ball_self r⟩)⟩
  have b := h.and ((typical f).and (ae_restrict_mem measurableSet_ball))
  obtain ⟨w,q,t,hw⟩ := b.exists
  refine ⟨n w,?_⟩
  filter_upwards [b] with z u
  obtain ⟨p,v,hz⟩ := u
  exact agree p q (fun a d => ⟨fun l => (v a).1 d l w hw,fun l => (t a).1 d l z hz⟩)
    (fun a j l => (v a).2 j l w hw)

end QINilpotent.PaperII.Hankel
