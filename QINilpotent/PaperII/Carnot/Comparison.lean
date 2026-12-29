module

public import QINilpotent.PaperII.Carnot.Kernel
public import QINilpotent.PaperII.Carnot.Block
public import QINilpotent.PaperII.Carnot.Normal

/-! Paper II §2, red:shift. We state both translation identities in
the third quotient and recover the bracket identity in the algebra
itself. The differentiation point can be chosen independently of
the point where the translations are compared. -/
@[expose] public section
namespace QINilpotent.PaperII.Stratified
open MeasureTheory Measure NNReal TopologicalSpace

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] {E : Submodule ℝ V}

theorem bracket_ideal : bracketSpan e i E ≤ H.idealSpace E := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,b,hb,rfl⟩
  exact H.generated_ideal E (i a) (H.incl_ideal E hb)

theorem ideal_line {b : L} (h : b ∈ H.idealSpace E) : inLie e (H.horizontal.I E) b :=
  fun t => (H.matches_ideal E _).mpr (Submodule.smul_mem _ t h)

variable [IsIsometricSMul G G] [FiniteDimensional ℝ V] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {μ : Measure G}
    [IsHaarMeasure μ] {B : G ≃ G} {K J : ℝ≥0} {A : G →* G} {a : V →ₗ[ℝ] V} {o : G}

theorem comparison (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm) (one : B 1 = 1)
    (hc : H.tensor.common = ⊥)
    (inv : ∀ᵐ x ∂μ, ∀ b, blockAt H.horizontal B x b → E.map b = E)
    (branch : (∀ x ∈ E, ∀ y ∈ E, ∀ z ∈ E, H.tensor.T x y z = 0) ∨
      ((∀ x ∈ E, ∀ y, ∀ z ∈ H.tensor.restricted E, H.tensor.T x y z = 0) ∧
        affineLeaf H.horizontal E (H.tensor.restricted E)))
    (lim : limitAt D B o A) (gr : ∀ r : ℝ, 0 < r → ∀ u, A (D.δ r u) = D.δ r (A u))
    (lift : ∀ v, A (H.horizontal.lift v) = H.horizontal.lift (a v)) :
    let T := e.logHom e A (lim.lip hf).continuous
    let q := H.truncation.third.q
    (∀ x, H.horizontal.p (B x) - a (H.horizontal.p x) ∈ H.tensor.comparison E) ∧
    (∀ b ∈ filtration e i 1, b ∈ H.idealSpace E → ∀ t : ℝ, ∀ x : G,
      q (B (x * e.exp (t • b))) = q (B x) * q (e.exp (t • T b)) ∧
      q (B (e.exp (t • b) * x)) = q (e.exp (t • T b)) * q (B x)) ∧
    ∀ b ∈ bracketSpan e i E, ∀ x : G,
      e.ad (i (H.horizontal.p (B x))) (T b) = T (e.ad (i (H.horizontal.p x)) b) := by
  intro T q
  obtain ⟨proj,shift⟩ := translation_comparison H.grading H.truncation.law hf hi one
    H.generates hc (H.invariant_ae E hf inv) branch lim gr lift
  have act (b : L) (t : ℝ) : A (e.exp (t • b)) = e.exp (t • T b) := by
    rw [← map_smul T]
    exact (e.exp_logHom e A (lim.lip hf).continuous _).symm
  refine ⟨proj,?_,?_⟩
  · intro b hb h t x
    obtain ⟨r,l,_⟩ := shift b hb (H.ideal_line h) t x
    rw [← act]
    exact ⟨r,l⟩
  · intro b hb x
    have mem := bracketSpan_le e i E hb
    have bij := (H.block_equiv hf hi (a := a) (x := o) ⟨A,lim,gr,lift⟩).1
    have layer : T b ∈ stratum e i 1 := by
      rw [← map_stratum (e := e) (i := i) T.toLinearMap a bij.2
        (H.log_lift (lim.lip hf).continuous lift)
        (ExpChart.logHom_ad H.smooth H.smooth A (lim.lip hf).continuous) 1]
      exact ⟨b,mem,rfl⟩
    have eq := (shift b (stratum_le_filtration le_rfl mem)
      (H.ideal_line (H.bracket_ideal hb)) 1 x).2.2
    change H.second (e.exp.symm (A (e.exp ((1 : ℝ) • b)))) (H.horizontal.p (B x)) =
      H.second (e.exp.symm (A (e.exp ((1 : ℝ) • b)))) (a (H.horizontal.p x)) at eq
    rw [act,one_smul,e.exp.symm_apply_apply,H.second_eval,H.second_eval,H.layer_eq layer] at eq
    rw [eq,← H.log_lift (lim.lip hf).continuous lift]
    exact (ExpChart.logHom_ad H.smooth H.smooth A (lim.lip hf).continuous _ _).symm

end QINilpotent.PaperII.Stratified
