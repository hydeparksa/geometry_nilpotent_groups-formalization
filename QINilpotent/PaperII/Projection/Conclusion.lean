module

public import QINilpotent.PaperII.Projection.Generic

/-! Paper II, Proposition flux:separate. A different
functional can be used for each commuting plane and for each
branch to be singled out. -/
@[expose] public section
namespace QINilpotent.PaperII.Projection
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible
open QINilpotent.PaperII.Fibres ChartPolynomial FiniteType
open QINilpotent.PaperII.Moments
open PlaneCR
open PowerSum Complex Graph
open scoped RealInnerProductSpace

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {x : G} {s U W : Set G} {a b f : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}
variable {d : Data H μ F s U W} {p q : G → ℝ} {a₀ : ℝ}
variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup Z] [Module ℝ Z]
    {X : Z →ₗ[ℝ] V →ₗ[ℝ] E} {u : G → Z} {R : G → V →ₗ[ℝ] E} {g : G → E}
    {y : V} {A : E →ₗ[ℝ] E} {B : Branch H X R}
    {T : ℂ →L[ℝ] V} {ℓ : E →L[ℝ] ℂ}
open Separation
variable {S : Set (Branch H X R)} {j : S}

def directions (e : ExpChart G L) (i : V →ₗ[ℝ] L) :=
  {v | ∃ T : ℂ →L[ℝ] V, Flat e i T ∧ Pair T ∧ v ∈ range T}

def Spans (e : ExpChart G L) (i : V →ₗ[ℝ] L) : Prop :=
  Submodule.span ℝ (directions e i) = ⊤

theorem admissible (k : Scaled X) (p : Spans e i) (h : Equation H μ F s X R g u)
    (t : S.Countable) (a : ∀ᵐ x ∂μ, x ∈ s → ∃ B ∈ S, g x = B.P (F x) ∧ u x = B.Q (F x))
    (j : S) : Law H μ F (piece s F g j.val) := by
  refine of_span H h.law.lip h.nonsingular
    (Separation.measurable h.law.measurable h.law.lip.continuous h.lip.continuous _) p ?_
  rintro U W w _ ⟨T,f,b,z,rfl⟩ φ
  obtain ⟨ℓ,c,d⟩ := choose μ k b t j
  exact slice w h t a f c d φ z

theorem flux_separate (r : 3 ≤ finrank ℝ V) (p : Spans e i)
    (k : Scaled X) (h : Equation H μ F s X R g u) :
    NoRankOne X ∧ Splits H μ F s X R g u := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (M := V) (by omega)
  have f := k.rank r
  obtain ⟨S,t,a⟩ := red_moment h k.injective f
  exact ⟨f,partition h k.injective t a fun B b => admissible k p h t a ⟨B,b⟩⟩

end QINilpotent.PaperII.Projection
