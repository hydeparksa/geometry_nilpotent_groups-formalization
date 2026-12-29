module

public import QINilpotent.PaperII.ShortSecant.Returns

/-! At a typical fibre two inverse branches giving the same reading also give the same relative derivative. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Complex Weak Stratified Fibres Admissible Graph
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
variable {s : Set G} {x : G} {v : V} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {b : G → A}
variable {ρ : ℕ → ℝ} {w : ℕ → G}

noncomputable def tick (n : ℕ) := 1 / ((n:ℝ)+1)

theorem tick_pos (n : ℕ) : 0 < tick n := by unfold tick;positivity

theorem tick_limit : Tendsto tick atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall tick_pos⟩

omit [IsIsometricSMul G G] in
theorem same_secant (H : Stratified e D i c) (μ : Measure G) [IsHaarMeasure μ]
    (l : Continuous F) (b : Continuous m) (v : V) :
    ∀ᵐ y ∂μ, ∀ x x', F x = y → F x' = y → m x = m x' →
      Secants H F v m x → Secants H F v m x' →
      relativeD H F m x v = relativeD H F m x' v := by
  let a := fun n => e.exp (tick n • i v)
  have t := tick_limit.mono_right nhdsWithin_le_nhds
  have ta : Tendsto a atTop (𝓝 1) := by
    simpa only [zero_smul,e.zero] using! (e.exp.continuous.tendsto _).comp (t.smul_const (i v))
  filter_upwards [simultaneous e μ ta l b] with y q x x' fx fy eq p p'
  choose r u z w m₁ m₂ f g h using fun n => q x x' fx fy eq (tick n) (tick_pos n) n
  have t₁ : Tendsto z atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (m₁ n).le) t)
  have t₂ : Tendsto w atTop (𝓝 x') := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (m₂ n).le) t)
  have p₀ := tick_limit.comp (tendsto_atTop_mono u tendsto_id)
  have q₁ := p _ _ p₀ t₁ (by rw [fx]; exact f)
  have q₂ := p' _ _ p₀ t₂ (by rw [fy]; exact g)
  simp only [eq,h] at q₁
  exact tendsto_nhds_unique q₁ q₂

theorem AreaMap.equal_relative (h : AreaMap H μ F univ) (p : Flat e i T) (b : Splits T)
    (a : LocallyLipschitz m) (v : V) :
    ∀ᵐ y ∂μ, ∀ x x', F x = y → F x' = y → m x = m x' →
      relativeD H F m x v = relativeD H F m x' v := by
  have q := h.avoid ((h.secants p b a v).mono fun _ d _ => d)
  filter_upwards [q,same_secant H μ h.lip.continuous a.continuous v] with y g t x x' f f' e
  exact t x x' f f' e (g x (mem_univ _) f) (g x' (mem_univ _) f')

end QINilpotent.PaperII.Short
