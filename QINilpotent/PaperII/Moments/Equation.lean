module

public import QINilpotent.PaperII.Moments.Rank
public import QINilpotent.PaperII.Moments.Cancellation

/-! The row equation in §8. The moment argument will work even
without measurability of the given parameter, since it is eliminated
before any integration. -/
@[expose] public section
namespace QINilpotent.PaperII.Moments
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible
open QINilpotent.PaperII.Fibres ChartPolynomial FiniteType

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
    {ι κ : Type*} [Fintype ι] [Fintype κ] (v : Basis ι ℝ V) (w : Basis κ ℝ E)

structure Equation (H : Stratified e D i c) (μ : Measure G) (F : G → G) (s : Set G)
    (X : Z →ₗ[ℝ] V →ₗ[ℝ] E) (R : G → V →ₗ[ℝ] E) (g : G → E) (u : G → Z) : Prop where
  law : Law H μ F s
  nonsingular : Nonsingular e D μ F
  lip : LocallyLipschitz g
  poly : IsPoly e R
  identity : ∀ᵐ x ∂μ, x ∈ s →
    Admissible.diff e i g x = (X (u x) + R (F x)).comp (H.pansuBlock F x)

omit [BorelSpace G] [IsHaarMeasure μ] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [SecondCountableTopology G] [FiniteDimensional ℝ E] in
theorem Equation.restrict (h : Equation H μ F s X R g u) (z : Law H μ F U)
    (l : U ⊆ s) : Equation H μ F U X R g u :=
  ⟨z,h.nonsingular,h.lip,h.poly,h.identity.mono fun _ k m => k (l m)⟩

omit [Group G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [IsHaarMeasure μ]
    [SecondCountableTopology G] [IsIsometricSMul G G] [LocallyCompactSpace G] [Fintype κ] in
theorem lip_coord (l : LocallyLipschitz g) (j : κ) : LocallyLipschitz (fun x => w.coord j (g x)) :=
  (w.coord j).toContinuousLinearMap.lipschitzWith.locallyLipschitz.comp l

omit [Fintype κ] in
theorem diff_coord (H : Stratified e D i c) (μ : Measure G) [IsHaarMeasure μ]
    (l : LocallyLipschitz g) (j : κ) :
    ∀ᵐ x ∂μ, Admissible.diff e i (fun x => w.coord j (g x)) x =
      (w.coord j).comp (Admissible.diff e i g x) := by
  filter_upwards [basis_ae H μ l] with x k
  apply (finBasis ℝ V).ext
  intro r
  rw [diff_basis]
  exact ((w.coord j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ (k r)).deriv

theorem Equation.cofactor (h : Equation H μ F s X R g u) :
    ∀ᵐ x ∂μ, x ∈ s → ∀ j y,
      Admissible.diff e i (fun x => w.coord j (g x)) x (H.cofactorField F y x) =
        w.coord j ((X (u x) + R (F x)) y) * signed e D F x := by
  filter_upwards [ae_all_iff.mpr (diff_coord w H μ h.lip),h.identity] with x k d
  intro m j y
  rw [k j,d m,LinearMap.comp_apply,LinearMap.comp_apply,H.block_cofactor h.law.lip,
    map_smul,map_smul,smul_eq_mul,mul_comm]

end QINilpotent.PaperII.Moments
