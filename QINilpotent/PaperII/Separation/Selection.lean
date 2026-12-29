module

public import QINilpotent.PaperII.Separation.Difference
public import QINilpotent.PaperII.Separation.Rank

/-! Two applications of localisation for each separating direction.
On the projected coincidence set the differentiated equation determines
the parameter, so one can select the full coincidence set there. -/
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

theorem detects (h : Equation H μ F s X R g u) (B : Branch H X R)
    (k : ∀ z, (∀ v, A (X z v) = 0) → z = 0) :
    ∀ᵐ x ∂μ, x ∈ s → A (difference F g B x) = 0 → u x = B.Q (F x) := by
  have t := A.toContinuousLinearMap.lipschitzWith.locallyLipschitz.comp (lip h.law.lip h.lip B)
  have z (x : G) : Admissible.diff e i (fun _ : G => (0:E)) x = 0 :=
    diff_at fun v => hasDerivAt_const _ _
  have l := diff_agree H μ t (LipschitzWith.const (0:E)).locallyLipschitz
  filter_upwards [projected_derivative h B A,l,h.nonsingular] with x a d n
  intro m r
  have b : Admissible.diff e i (A ∘ difference F g B) x = 0 := (d r).trans (z x)
  apply sub_eq_zero.mp
  apply k
  intro v
  have p := a m v
  rw [b,LinearMap.zero_apply] at p
  exact (smul_eq_zero.mp p.symm).resolve_left n

theorem single (h : Equation H μ F s X R g u) (B : Branch H X R) (a : Separates X y) :
    divFree μ e i ((piece s F g B).indicator (H.cofactorField F y)) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  obtain ⟨A,p,q⟩ := a
  let f := difference F g B
  let T := s ∩ (A ∘ f) ⁻¹' {0}
  have l : LocallyLipschitz f := lip h.law.lip h.lip B
  have k : LocallyLipschitz (A ∘ f) := A.toContinuousLinearMap.lipschitzWith.locallyLipschitz.comp l
  have m : MeasurableSet T :=
    h.law.measurable.inter ((measurableSet_singleton _).preimage k.continuous.measurable)
  have c := H.cofactor_field μ h.law.lip y
  have b : divFree μ e i (T.indicator (H.cofactorField F y)) := by
    refine Admissible.select H c h.law.measurable (h.law.free y) k ?_ (measurableSet_singleton _)
    filter_upwards [projected_derivative h B A] with x d r
    rw [d r,p,smul_zero]
  have e : piece s F g B = T ∩ f ⁻¹' {0} := by
    ext x
    simp only [piece,T,mem_inter_iff,mem_preimage,mem_singleton_iff,Function.comp_apply,
      f,difference,mem_ofPred_eq,sub_eq_zero]
    exact ⟨fun z => ⟨⟨z.1,by rw [z.2,sub_self,map_zero]⟩,z.2⟩,fun z => ⟨z.1.1,z.2⟩⟩
  rw [e]
  refine Admissible.select H c m b l ?_ (measurableSet_singleton _)
  filter_upwards [detects h B q,derivative h B] with x d r t
  rw [r t.1,d t.1 t.2,sub_self,map_zero,LinearMap.zero_apply]

theorem admissible (h : Equation H μ F s X R g u) (b : Spanning X) (B : Branch H X R) :
    Law H μ F (piece s F g B) :=
  law_of_span H h.law.lip h.nonsingular
    (measurable h.law.measurable h.law.lip.continuous h.lip.continuous B)
    b (fun _ m => single h B m)

end QINilpotent.PaperII.Separation
