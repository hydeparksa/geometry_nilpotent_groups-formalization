module

public import QINilpotent.PaperII.PowerSum.Parts

/-! A functional on the output space turns the cofactor
identity into the Cauchy–Riemann equations. Holomorphic powers
preserve this relation. -/
@[expose] public section
namespace QINilpotent.PaperII.PowerSum
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible
open QINilpotent.PaperII.Fibres ChartPolynomial FiniteType
open QINilpotent.PaperII.Moments
open PlaneCR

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
    {T : ℂ →L[ℝ] V} {ℓ : E →L[ℝ] ℂ}
open Complex Separation Graph

def Compatible (X : Z →ₗ[ℝ] V →ₗ[ℝ] E) (T : ℂ →L[ℝ] V) (ℓ : E →L[ℝ] ℂ) : Prop :=
  ∀ z, ℓ (X z (T I)) = I • ℓ (X z (T 1))

theorem source (h : Equation H μ F s X R g u) (B : Branch H X R) (c : Compatible X T ℓ) :
    ∀ᵐ x ∂μ, x ∈ s →
      Admissible.diff e i (ℓ ∘ difference F g B) x (H.cofactorField F (T I) x) =
        I • Admissible.diff e i (ℓ ∘ difference F g B) x (H.cofactorField F (T 1) x) := by
  have t := chain H μ (Separation.lip h.law.lip h.lip B) ℓ.differentiable
  filter_upwards [Separation.derivative h B,t] with x a b m
  rw [b,ℓ.fderiv]
  simp only [LinearMap.comp_apply,ContinuousLinearMap.coe_coe,a m,
    H.block_cofactor h.law.lip,map_smul,c _,smul_comm (signed e D F x) I]

omit [FiniteDimensional ℝ E] [BorelSpace G] [μ.IsHaarMeasure] [SecondCountableTopology G] in
theorem lip_power (h : Equation H μ F s X R g u) (B : Branch H X R)
    (ℓ : E →L[ℝ] ℂ) (k : ℕ) :
    LocallyLipschitz (fun x => ℓ (difference F g B x) ^ k) := by
  have t : ContDiff ℝ 1 (fun z : ℂ => z ^ k) := by fun_prop
  exact t.locallyLipschitz.comp (ℓ.lipschitzWith.locallyLipschitz.comp
    (Separation.lip h.law.lip h.lip B))

theorem power_CR (w : Window F U W) (h : Law H μ F s)
    (j : ∀ᵐ x ∂μ, signed e D F x ≠ 0) {a : G → ℂ} (l : LocallyLipschitz a)
    (b : ∀ᵐ x ∂μ, x ∈ s →
      Admissible.diff e i a x (H.cofactorField F (T I) x) =
        I • Admissible.diff e i a x (H.cofactorField F (T 1) x)) (k : ℕ) :
    CR μ e i T W (weight F (s ∩ U) (signed e D F) (fun x => a x ^ k)) := by
  let P (z : ℂ) := z ^ k
  have t : Differentiable ℂ P := by unfold P; fun_prop
  have r : ContDiff ℝ 1 P := by unfold P; fun_prop
  refine weak_CR w h j (r.locallyLipschitz.comp l) ?_
  filter_upwards [b,chain H μ l (t.restrictScalars ℝ)] with x d q m
  change Admissible.diff e i (P ∘ a) x _ = I • Admissible.diff e i (P ∘ a) x _
  rw [q,((t _).hasFDerivAt.restrictScalars ℝ).fderiv,LinearMap.comp_apply,
    LinearMap.comp_apply,d m]
  exact map_smul (fderiv ℂ P (a x)) I _

theorem powers (w : Window F U W) (h : Equation H μ F s X R g u)
    (B : Branch H X R) (c : Compatible X T ℓ) (k : ℕ) :
    CR μ e i T W (weight F (s ∩ U) (signed e D F)
      (fun x => ℓ (difference F g B x) ^ k)) := by
  exact power_CR w h.law h.nonsingular
    (ℓ.lipschitzWith.locallyLipschitz.comp (Separation.lip h.law.lip h.lip B)) (source h B c) k

end QINilpotent.PaperII.PowerSum
