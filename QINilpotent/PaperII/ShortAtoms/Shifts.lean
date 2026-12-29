module

public import QINilpotent.PaperII.ShortAtoms.Readings

/-! At a level with nonzero aggregate weight, each sufficiently fine difference has to meet the same level again. Properness yields a sequence of genuine inverse secants. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Area Crossing Graph Stratified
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
variable {ι : Type*} {a : ι → G → ℂ} {p : ι → Prop} {b f g : G → ℂ}
    {y x : G} {h : AreaMap H μ F univ}

theorem tick_bound {k : ℕ → ℕ} (a : ∀ j, 0 < k j) (b : ∀ j, k j ≤ n) :
    Tendsto (fun j => (k j : ℝ) * tick j) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,Eventually.of_forall fun j => mul_pos (by exact_mod_cast a j) (tick_pos j)⟩
  have t := (tick_limit.mono_right nhdsWithin_le_nhds).const_mul (n:ℝ)
  rw [mul_zero] at t
  exact squeeze_zero (fun j => mul_nonneg (Nat.cast_nonneg _) (tick_pos j).le)
    (fun j => mul_le_mul_of_nonneg_right (by exact_mod_cast b j) (tick_pos j).le) t

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] [SecondCountableTopology G]
    [BorelSpace G] [IsHaarMeasure μ] [IsIsometricSMul G G] in
theorem AreaMap.compact_lift (h : AreaMap H μ F univ) {w : ℕ → G}
    (c : Tendsto (F ∘ w) atTop (𝓝 y)) :
    ∃ x, F x = y ∧ ∃ r : ℕ → ℕ, StrictMono r ∧ Tendsto (w ∘ r) atTop (𝓝 x) := by
  have d := h.growth.compact D h.lip.continuous (compact_ball_one D (dist y 1 + 1))
  have v : ∀ᶠ n in atTop, w n ∈ F ⁻¹' closedBall 1 (dist y 1 + 1) := by
    filter_upwards [c (ball_mem_nhds y zero_lt_one)] with n a
    refine mem_closedBall.mpr <| (dist_triangle _ y _).trans ?_
    rw [add_comm]
    exact add_le_add le_rfl (mem_ball.mp a).le
  obtain ⟨x,_,r,m,u⟩ := d.tendsto_subseq' v.frequently
  exact ⟨x,tendsto_nhds_unique ((h.lip.continuous.tendsto x).comp u)
    (c.comp m.tendsto_atTop),r,m,u⟩

variable [Countable ι]

theorem Readings.repeat_level (b₀ : Readings μ e i D F T n b a p) (h : AreaMap H μ F univ) :
    ∀ᵐ y ∂μ, ∀ x, aggregate e D F b a p x y ≠ 0 →
      ∃ (ρ : ℕ → ℝ) (w : ℕ → G), Tendsto ρ atTop (𝓝[>] 0) ∧
        ∀ j, F (w j) = y * e.exp (ρ j • i (T 1)) ∧ Level a p (w j) x := by
  filter_upwards [ae_all_iff.mpr fun j => b₀.string h (tick j • (1:ℂ)) 0] with y q x d
  have exists_shift (j : ℕ) :
      ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ ∃ w, F w = y * e.exp (((k:ℝ)*tick j) • i (T 1)) ∧
        Level a p w x := by
    by_contra! r
    have t := (q j).1.at_level (q j).2 x
    have v := step_head (f := aggregate e D F b a p x ∘ Graph.sheet e i T y) (z := 0)
      (u := tick j • (1:ℂ)) (n := n) (fun k a g => ?_) t
    · exact d (by simpa only [Function.comp_apply,PlaneCR.zero] using v)
    by_contra c
    obtain ⟨w,e₀,w₀⟩ := aggregate_nonzero c
    refine r k a g w ?_ w₀
    rw [zero_add,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,Graph.sheet,map_smul T,map_smul i] at e₀
    exact e₀
  choose k d v w g z using exists_shift
  exact ⟨_,w,tick_bound d v,fun j => ⟨g j,z j⟩⟩

end QINilpotent.PaperII.Short
