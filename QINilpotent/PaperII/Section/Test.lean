module

public import QINilpotent.PaperII.Section.Approximation
public import QINilpotent.PaperII.Section.LocalDegree

/-! A local section has a non-zero degree integral against a suitable
smooth test in every ball centred at the value of the section. -/
@[expose] public section
namespace QINilpotent.PaperII.Section
open Module Filter Topology Set Metric MeasureTheory Measure Degree
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {s F g h : L → L} {χ ψ η : L → ℝ} {x y : L} {r : ℝ}
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]

theorem test (hs : Continuous s) (hF : Continuous F)
    (b : ContDiff ℝ ∞ χ) (c : HasCompactSupport χ)
    (o : χ =ᶠ[𝓝 x] fun _ => 1) (e : ∀ z ∈ tsupport χ, F (s z) = z) (p : 0 < r) :
    ∃ (g : L → L) (ζ : L → ℝ), ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ ζ ∧
      (∀ z, dist (g z) (s z) < r) ∧ (∀ w, ζ w ≠ 0 → dist w (s x) < r) ∧
      0 < chartIntegral ν χ ζ g := by
  let ψ : ContDiffBump (s x) := ⟨r / 2,r,half_pos p,half_lt_self p⟩
  have n : ∀ᶠ z in 𝓝 x, χ z = 1 ∧ dist (s z) (s x) < r / 4 :=
    o.and ((hs.tendsto x).eventually (ball_mem_nhds _ (by positivity : 0 < r / 4)))
  obtain ⟨R,Rp,m⟩ := Metric.mem_nhds_iff.mp n
  obtain ⟨η,k,cη,bη,aη,pη⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (ball_mem_nhds x (half_pos Rp))
  have one (z : L) (hz : z ∈ tsupport η) : χ =ᶠ[𝓝 z] fun _ => 1 := by
    have d := ball_subset_ball (half_lt_self Rp).le (k hz)
    filter_upwards [isOpen_ball.mem_nhds d] with w hw using (m hw).1
  obtain ⟨ε,pε,q⟩ := stable ν b c bη continuous_id one
  obtain ⟨g,h,bg,bh,dg,dh⟩ := approximate hs hF c.isCompact e
    (lt_min pε (half_pos Rp)) (by positivity : 0 < r / 4)
  refine ⟨g,density ψ η h,bg,smooth_density ψ.contDiff bη bh,
    fun z => (dg z).trans (by linarith),?_,?_⟩
  · intro w hw
    have f : w ∈ Function.support ⇑ψ := left_ne_zero_of_mul hw
    rw [ψ.support_eq] at f
    exact mem_ball.mp f
  · have a : chartIntegral ν χ η id = chartIntegral ν χ η (h ∘ g) :=
      q id (h ∘ g) contDiff_id (bh.comp bg) (by intro z _; simpa using pε)
        fun z hz => (lt_min_iff.mp (dh z (tsupport_fderiv_subset ℝ hz))).1
    have pos := positive ν (fun z hz => (one z hz).eq_of_nhds) bη cη
      (fun z => (aη (mem_range_self z)).1) pη
    rw [a, composite ν bg bh] at pos
    · exact pos
    intro z hz t
    have d := (lt_min_iff.mp (dh z hz)).2
    rw [dist_comm] at d
    have u := dist_triangle z (h (g z)) x
    have l := mem_ball.mp (k t)
    have j := (m (mem_ball.mpr (by linarith : dist z x < R))).2
    apply ψ.one_of_mem_closedBall
    change dist (g z) (s x) ≤ r / 2
    linarith [dg z, dist_triangle (g z) (s z) (s x)]

end QINilpotent.PaperII.Section
