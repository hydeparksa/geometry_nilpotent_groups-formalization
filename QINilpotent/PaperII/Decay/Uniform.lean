module

public import QINilpotent.PaperII.Decay.Probes

/-! Compact families of probes. A finite approximation in the uniform
norm makes the coefficient of the quadratic term uniform at a fixed
radius. The leading coefficient remains independent of that radius. -/
@[expose] public section
namespace QINilpotent.PaperII.Decay
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Cartan Variation
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]


open Energy

omit [SecondCountableTopology G] [IsIsometricSMul G G] [MeasurableSpace G] [BorelSpace G]
    [IsHaarMeasure μ] [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
include D in
theorem finite_tests {X : Type*} [MetricSpace X] [CompactSpace X] {θ : ℝ} (hθ : 0 < θ)
    (ζ : X → Test e (ball (1 : G) 2)) (hc : Continuous (fun z : X × G => (ζ z.1).val z.2)) :
    ∃ t : Set X, t.Finite ∧ ∀ g, ∃ y ∈ t, ∀ x ∈ closedBall (1 : G) 2,
      ‖(ζ g - ζ y).val x‖ ≤ θ := by
  have cp := isCompact_univ (X := X) |>.prod (compact_ball_one D 2)
  obtain ⟨δ,hd,h⟩ := Metric.uniformContinuousOn_iff.mp
    (cp.uniformContinuousOn_of_continuous hc.continuousOn) θ hθ
  obtain ⟨t,ft,a⟩ := Metric.totallyBounded_iff.mp (isCompact_univ (X := X)).totallyBounded δ hd
  refine ⟨t,ft,fun g => ?_⟩
  obtain ⟨y,hy,b⟩ := mem_iUnion₂.mp (a (mem_univ g))
  refine ⟨y,hy,fun x hx => ?_⟩
  rw [Submodule.coe_sub,Pi.sub_apply,← dist_eq_norm_sub]
  exact (h (g,x) ⟨mem_univ _,hx⟩ (y,x) ⟨mem_univ _,hx⟩
    (by simpa only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] using mem_ball.mp b)).le

variable [FiniteDimensional ℝ V] {S A U : ℝ}

theorem uniform_probes (hs : H.tensor.first = ⊥) (S : ℝ) (ha : 0 ≤ A) (hu : 2 ≤ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : ℝ, 0 < θ → 3*θ ≤ 2 →
      ∀ {X : Type*} [MetricSpace X] [CompactSpace X] (ζ : X → Test e (ball (1 : G) 2)),
      Continuous (fun z : X × G => (ζ z.1).val z.2) → (∀ g, Probe μ θ (ζ g)) → ∀ z,
      ∃ δ > 0, ∀ j : CentredMap H μ S A U, energy H μ j.val U < δ → ∀ g,
        ‖observable H μ j.val j.property.1 (ζ g - ζ z)‖ ≤
          C * θ * Real.sqrt (energy H μ j.val U) := by
  obtain ⟨n,C,hc,b⟩ := moment_estimate H μ hs S ha hu
  obtain ⟨K,hk,d⟩ := probe_moments H μ n
  obtain ⟨B,hb,f⟩ := test_uniform H μ S U ha
  refine ⟨B + C*K + 1,by positivity,fun θ hθ ht X _ _ ζ hζ p z => ?_⟩
  obtain ⟨t,ft,h⟩ := finite_tests (D := D) hθ ζ hζ
  choose T hT q using fun y => b (ζ y - ζ z)
  have near : ∀ᶠ a : ℝ in 𝓝 0, ∀ y ∈ t, T y * Real.sqrt a < θ := by
    refine (eventually_all_finite ft).mpr (fun y _ => ?_)
    have l : Continuous (fun x => T y * Real.sqrt x) := continuous_const.mul Real.continuous_sqrt
    exact l.continuousAt.eventually (gt_mem_nhds (by simpa using hθ))
  obtain ⟨δ,hd,k⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨δ,hd,fun j hj g => ?_⟩
  obtain ⟨y,hy,approx⟩ := h g
  let E := energy H μ j.val U
  have he : 0 ≤ E := energy_nonneg H μ j.val U
  have ty : T y * Real.sqrt E < θ := k
    (show E ∈ ball (0 : ℝ) δ by simpa [mem_ball,Real.dist_eq,abs_of_nonneg he] using hj) y hy
  have tye : T y * E ≤ θ * Real.sqrt E := by
    simpa only [mul_assoc,Real.mul_self_sqrt he] using
      mul_le_mul_of_nonneg_right ty.le (Real.sqrt_nonneg E)
  rw [← sub_add_sub_cancel (ζ g) (ζ y) (ζ z),map_add]
  refine (norm_add_le _ _).trans ((add_le_add (f _ θ hθ.le approx j) (q y j)).trans ?_)
  refine (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (d θ hθ ht _ _ (p y) (p z)) hc) (Real.sqrt_nonneg E)) tye)).trans ?_
  dsimp only [E]
  exact le_of_eq (by ring)

noncomputable def smoothed {μ : Measure G} (φ : Mollifier e μ) (F : G → G) (g : G) :=
  ∫ y, φ.test.val y • H.offset F (g*y) ∂μ

theorem smooth_bound (hs : H.tensor.first = ⊥) (S : ℝ) (ha : 0 ≤ A) (hu : 2 ≤ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : ℝ, 0 < θ → 3*θ ≤ 2 →
      ∀ φ : Mollifier e μ, tsupport φ.test.val ⊆ ball (1 : G) θ →
      ∃ δ > 0, ∀ j : CentredMap H μ S A U, energy H μ j.val U < δ →
        ∀ g ∈ ball (1 : G) (2*θ), ‖smoothed H φ j.val g - smoothed H φ j.val 1‖ ≤
          C * θ * Real.sqrt (energy H μ j.val U) := by
  obtain ⟨C,hc,h⟩ := uniform_probes H μ hs S ha hu
  refine ⟨C,hc,fun θ hθ ht φ hφ => ?_⟩
  let X := closedBall (1 : G) (2*θ)
  have : CompactSpace X := isCompact_iff_compactSpace.mp (compact_ball_one D (2*θ))
  choose ζ p q using fun g : X => probe_exists H μ φ hφ ht g.property
  have hc' : Continuous (fun z : X × G => (ζ z.1).val z.2) := by
    simp only [q]
    exact (test_cont φ.test).comp ((continuous_subtypeVal.comp continuous_fst).inv.mul continuous_snd)
  let z : X := ⟨1,mem_closedBall_self (by positivity)⟩
  obtain ⟨δ,hd,d⟩ := h θ hθ ht ζ hc' p z
  refine ⟨δ,hd,fun j hj g hg => ?_⟩
  have eq (y : X) : observable H μ j.val j.property.1 (ζ y) = smoothed H φ j.val y.val := by
    rw [observable_eq,← integral_mul_left_eq_self _ y.val]
    simp only [q,inv_mul_cancel_left,smoothed]
  have u := d j hj ⟨g,ball_subset_closedBall hg⟩
  rw [map_sub,eq,eq] at u
  exact u

end QINilpotent.PaperII.Decay
