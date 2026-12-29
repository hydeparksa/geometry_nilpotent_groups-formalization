module

public import QINilpotent.PaperII.ShortGrowth.Volume

/-! Growth of the total variation on balls controls every pairing with a test moving along a commuting plane. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Complex Weak Graph Stratified PlaneCR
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

def BallGrowth (μ : Measure G) (n : ℕ) (m : G → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → (∫ x in closedBall 1 R, ‖m x‖ ∂μ) ≤ C * R^n

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] in
theorem slide_radius (H : Stratified e D i c) (p : Flat e i T) (φ : Kernel e) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ z x, slide e i T φ.val z x ≠ 0 → dist x 1 ≤ B * (1+‖z‖) := by
  obtain ⟨K,b⟩ := p.lip H 1
  obtain ⟨a,t⟩ := (test_compact φ).isCompact.isBounded.subset_closedBall 1
  let B := max a 1 + K
  refine ⟨B,le_add_of_le_of_nonneg (le_max_right _ _) (coe_nonneg K),fun z x hx => ?_⟩
  let y := Graph.sheet e i T x (-z)
  have f : dist y 1 ≤ a := mem_closedBall.mp (t (subset_tsupport _ hx))
  have g : dist x y ≤ (K:ℝ) * ‖z‖ := by
    have d := b.dist_le_mul z 0
    rw [PlaneCR.zero,dist_zero_right] at d
    have q : y * Graph.sheet e i T 1 z = x := by
      simpa only [y,Graph.sheet,one_mul] using
        (show Graph.sheet e i T (Graph.sheet e i T x (-z)) z = x by
          rw [PlaneCR.add p H.smooth,neg_add_cancel,PlaneCR.zero])
    simpa only [← dist_mul_left y (Graph.sheet e i T 1 z) 1,q,mul_one] using d
  have aB : a ≤ B := le_add_of_le_of_nonneg (le_max_left _ _) (coe_nonneg K)
  have kB : (K:ℝ) ≤ B := le_add_of_nonneg_left (zero_le_one.trans (le_max_right _ _))
  apply (dist_triangle x y 1).trans
  rw [mul_add,mul_one,add_comm]
  exact add_le_add (f.trans aB) (g.trans (mul_le_mul_of_nonneg_right kB (norm_nonneg _)))

omit [SecondCountableTopology G] in
theorem BallGrowth.pair (g : BallGrowth μ n m) (H : Stratified e D i c)
    (p : Flat e i T) (l : LocallyIntegrable m μ) (φ : Kernel e) :
    Growth n (PlaneCR.pair μ e i T φ.val m) := by
  obtain ⟨B,b,r⟩ := slide_radius H p φ
  obtain ⟨C,c,d⟩ := g
  obtain ⟨M,q⟩ := (test_cont φ).bounded_above_of_compact_support (test_compact φ)
  have t := (norm_nonneg _).trans (q 1)
  have v := zero_le_one.trans b
  refine ⟨M * C * B^n,by positivity,fun z => ?_⟩
  let R := B * (1+‖z‖)
  have a : 1 ≤ R := one_le_mul_of_one_le_of_one_le b (le_add_of_nonneg_right (norm_nonneg _))
  have h := l.integrableOn_isCompact (compact_ball_one D R)
  rw [pairing H p μ]
  dsimp only
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall 1 R) (fun x hx => ?_)]
  · have f := h.norm.const_mul M
    have u : ∀ x, ‖term e i T φ.val m z x‖ ≤ M * ‖m x‖ := fun x => by
      rw [term,norm_smul]
      exact mul_le_mul_of_nonneg_right (q _) (norm_nonneg _)
    apply (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      f (ae_of_all _ u)).trans
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (d R a) t).trans_eq (by unfold R;rw [mul_pow];ring)
  have v : slide e i T φ.val z x = 0 := by
    by_contra n
    exact hx (mem_closedBall.mpr (r _ _ n))
  rw [term,v,zero_smul,norm_zero]

end QINilpotent.PaperII.Short
