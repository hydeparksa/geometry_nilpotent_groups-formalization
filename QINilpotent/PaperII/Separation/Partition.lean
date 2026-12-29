module

public import QINilpotent.PaperII.Separation.Selection

/-! Distinct pairs differ in their first polynomials. Delete all
overlaps of the coincidence sets at once. This preserves admissibility
and yields genuinely disjoint Borel pieces. -/
@[expose] public section
namespace QINilpotent.PaperII.Separation
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible
open QINilpotent.PaperII.Fibres ChartPolynomial FiniteType
open QINilpotent.PaperII.Moments

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {x : G} {s U W : Set G} {a b f : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}
variable {d : Data H μ F s U W} {p q : G → ℝ} {a₀ : ℝ}
variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup Z] [Module ℝ Z]
    {X : Z →ₗ[ℝ] V →ₗ[ℝ] E} {u : G → Z} {R : G → V →ₗ[ℝ] E} {g : G → E}
    {y : V} {A : E →ₗ[ℝ] E} {B : Branch H X R}
    {T : Set (Branch H X R)}

def Splits (H : Stratified e D i c) (μ : Measure G) (F : G → G) (s : Set G)
    (X : Z →ₗ[ℝ] V →ₗ[ℝ] E) (R : G → V →ₗ[ℝ] E) (g : G → E) (u : G → Z) : Prop :=
  ∃ (T : Set (Branch H X R)) (p : Branch H X R → Set G),
    T.Countable ∧ T.PairwiseDisjoint p ∧ (∀ᵐ x ∂μ, x ∈ s → ∃ b ∈ T, x ∈ p b) ∧
    ∀ b ∈ T, p b ⊆ s ∧ Law H μ F (p b) ∧
      ∀ᵐ x ∂μ, x ∈ p b → g x = b.P (F x) ∧ u x = b.Q (F x)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] [IsHaarMeasure μ] in
theorem unique (j : Function.Injective X) {C : Branch H X R} (n : B.P = C.P) : B = C := by
  have t : B.Q = C.Q := by
    funext y
    apply j
    apply add_right_cancel (b := R y)
    rw [← B.identity,← C.identity,n]
  cases B
  cases C
  simp only at n t
  cases n
  cases t
  rfl

theorem parameters (h : Equation H μ F s X R g u) (j : Function.Injective X) (B : Branch H X R) :
    ∀ᵐ x ∂μ, x ∈ piece s F g B → g x = B.P (F x) ∧ u x = B.Q (F x) := by
  filter_upwards [h.derivative B.value] with x a m
  have t := a m.1 m.2
  rw [B.identity] at t
  exact ⟨m.2,j (add_right_cancel t.symm)⟩

def exclusive (s : Set G) (F : G → G) (g : G → E) (T : Set (Branch H X R))
    (B : Branch H X R) := piece s F g B \ ⋃ C ∈ T \ {B}, piece s F g C

omit [FiniteDimensional ℝ E] in
theorem exclusive_ae (h : Equation H μ F s X R g u) (j : Function.Injective X)
    (t : T.Countable) (B : Branch H X R) : piece s F g B =ᵐ[μ] exclusive s F g T B := by
  have z : ∀ᵐ x ∂μ, ∀ C ∈ T \ {B}, B.P (F x) ≠ C.P (F x) := by
    apply (ae_ball_iff (t.mono sdiff_subset)).mpr
    intro C c
    exact h.nonsingular.separate H h.law.lip B.value C.value
      (fun r => c.2 (unique j r.symm))
  filter_upwards [z] with x a
  refine ⟨fun m => ⟨m,?_⟩,fun p => p.1⟩
  intro u
  obtain ⟨C,c,k⟩ := mem_iUnion₂.mp u
  exact a C c ((show g x = B.P (F x) from m.2).symm.trans k.2)

end QINilpotent.PaperII.Separation
