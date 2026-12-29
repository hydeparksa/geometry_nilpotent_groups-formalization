module

public import QINilpotent.PaperII.ShortGrowth.Pair
public import QINilpotent.PaperII.ShortArea.Push

/-! The moment-growth estimate. A bounded horizontal factor does not increase the growth order. -/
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
variable {s : Set G}

def Cost (d : ℕ) (b : G → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∀ R : ℝ, 1 ≤ R → dist x 1 ≤ R → ‖b x‖ ≤ C * R^d

omit [IsIsometricSMul G G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem Cost.bounded {C : ℝ} (h : ∀ x, ‖m x‖ ≤ C) : Cost 0 m :=
  ⟨C,(norm_nonneg _).trans (h 1),fun x _ _ _ => by simpa using h x⟩

omit [IsIsometricSMul G G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem Cost.mul (h : Cost n m) (t : Cost k r) : Cost (n+k) (fun x => m x * r x) := by
  obtain ⟨C,c,b⟩ := h
  obtain ⟨A,a,v⟩ := t
  refine ⟨C*A,by positivity,fun x R q p => ?_⟩
  rw [norm_mul,pow_add,mul_mul_mul_comm C]
  exact mul_le_mul (b x R q p) (v x R q p) (norm_nonneg _) (by positivity)

theorem AreaMap.moment_growth (h : AreaMap H μ F s)
    (l : LipschitzWith K F) (a : Continuous m) (t : Cost n m) :
    BallGrowth μ (H.dimension+n) (fibreSum e D F s m) := by
  obtain ⟨B,b,r⟩ := h.growth
  obtain ⟨A,g,u⟩ := t
  let R := max 1 B
  have v : 1 ≤ R := le_max_left _ _
  have p := zero_lt_one.trans_le v
  let M := ((K:ℝ)+1)^H.dimension
  have mM : 0 ≤ M := by unfold M;positivity
  let c := μ.real (closedBall 1 1)
  have hc : 0 ≤ c := measureReal_nonneg
  refine ⟨(M*A*c) * R^(H.dimension+n),by positivity,fun y hy => ?_⟩
  have k := compact_ball_one D y
  have f := h.growth.compact D l.continuous k
  have w := (Fibres.signed_local H μ h.lip).smul_continuous a
  refine (h.norm_on_compact k a.aestronglyMeasurable
    ((w.integrableOn_isCompact f).mono_set inter_subset_right)).trans ?_
  have hR : 1 ≤ R*y := one_le_mul_of_one_le_of_one_le v hy
  have q := compact_ball_one D (R*y)
  have e₀ : s ∩ F ⁻¹' closedBall 1 y ⊆ closedBall 1 (R*y) := fun x hx =>
    mem_closedBall.mpr <| (r x y hy (mem_closedBall.mp hx.2)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hy))
  apply (setIntegral_mono_set (w.integrableOn_isCompact q).norm
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all μ (fun _ hx => e₀ hx))).trans
  have u₀ (x) (hx : x ∈ closedBall 1 (R*y)) :
      ‖signed e D F x • m x‖ ≤ M * (A * (R*y)^n) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (signed_global H μ l x) (u x _ hR (mem_closedBall.mp hx))
      (norm_nonneg _) mM
  apply (setIntegral_mono_on (w.integrableOn_isCompact q).norm
    (integrableOn_const q.measure_lt_top.ne) q.measurableSet u₀).trans
  rw [setIntegral_const,smul_eq_mul,volume_ball H μ (zero_lt_one.trans_le hR)]
  unfold c
  rw [pow_add,pow_add,mul_pow,mul_pow]
  exact le_of_eq (by ring)

end QINilpotent.PaperII.Short
