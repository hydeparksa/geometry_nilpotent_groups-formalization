module

public import QINilpotent.PaperII.ShortDilation.Bound
public import QINilpotent.PaperII.Degree.Zoom

/-! Polynomial densities of volume growth are constant. The proof uses each rescaled test separately, so only integral growth is required. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Weak Stratified
variable {G L V : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [LocallyCompactSpace G] {B : G ≃ G}
    {J K : ℝ≥0} {F : G → G} {C : ℝ}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [FiniteDimensional ℝ V]
    {T : ℂ →L[ℝ] V} {u z : ℂ} {n k : ℕ} {m r : G → ℂ}

omit [FiniteDimensional ℝ V] [SecondCountableTopology G] [IsIsometricSMul G G] in
theorem BallGrowth.constant (H : Stratified e D i c) (h : BallGrowth μ H.dimension m)
    (l : LocallyIntegrable m μ) [MeasurableSpace L] [BorelSpace L]
    {A : Functional e univ} {p : L → ℂ}
    (eq : ∀ φ : Kernel e, A φ = ∫ x, φ.val x • m x ∂μ)
    (u : Poly n p) (b : Represents (μ.map e.exp.symm) A p) : m =ᵐ[μ] fun _ => p 0 := by
  have := haar_log e D μ H.smooth
  have f : LocallyIntegrable (fun _ : G => p 0) μ := locallyIntegrable_const _
  suffices v : ∀ᵐ x ∂μ, m x - p 0 = 0 from v.mono fun _ s => sub_eq_zero.mp s
  refine local_vanish (e := e) D (l.sub f) (fun φ => ?_)
  obtain ⟨B,hB⟩ := h.rescaled H l φ
  obtain ⟨_,a,q⟩ := weighted_integral (μ.map e.exp.symm) φ (u.weighted H)
  obtain ⟨_,z⟩ := bounded_polynomial _ a B (fun r t => by
    have w := zero_lt_one.trans_le t
    rw [← q r w.le,← integral_rescale H _ w,← b.2,eq]
    exact hB r t w)
  have one (x : L) : D.linear e 1 x = x := by
    apply e.exp.injective
    rw [D.linear_exp e zero_lt_one,Degree.delta_one H]
  have zero (x : L) : D.linear e 0 x = 0 := by
    rw [Dilations.linear,dite_eq_right (lt_irrefl _)]
    rfl
  have d := (q 1 zero_le_one).trans ((z 1).trans ((q 0 le_rfl).trans (z 0)).symm)
  simp only [one,zero] at d
  simp only [smul_sub]
  rw [integral_sub (l.integrable_smul_left_of_hasCompactSupport (test_cont φ) (test_compact φ))
    (f.integrable_smul_left_of_hasCompactSupport (test_cont φ) (test_compact φ)),
    ← eq,b.2,d,integral_chart μ e (fun x => φ.val x • p 0)]
  exact sub_self _

end QINilpotent.PaperII.Short
