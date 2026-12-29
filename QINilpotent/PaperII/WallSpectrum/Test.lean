module

public import QINilpotent.PaperII.WallSpectrum.Recover

/-! The positive test needs only eigenvalue equations modulo boundaries. -/
@[expose] public section
namespace QINilpotent.PaperII.WallSpectrum
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}

structure Candidate (H : Stratified e D i c) (Y : T) (μ α : T →ₗ[ℝ] ℝ)
    (θ t : ℝ) (j k : ℕ) (C : Chain L n) : Prop where
  degree : 0 < n
  cycle : C ∈ cyclesOn H (wall e i μ α) n
  live : C ∉ boundsOn H (wall e i μ α) n
  fixed : FixedClass H Y μ α C
  homogeneous : Homogeneous H (wall e i μ α) j C
  maximal : pushChain (step H μ α θ) _ C + (-Real.exp t) • C ∈ boundsOn H (wall e i μ α) n
  value : (j:ℝ) * θ - (k:ℝ) = t
  loss : 0 < k

theorem Setting.test (d : Setting H Y μ α θ) (f : Frame H μ α θ p w)
    {C : Chain L n} (b : Candidate H Y μ α θ (∑ l, w l) j k C) :
    positiveTest H (fullGroup H.horizontal) := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ b.degree).elim
  | succ n =>
    obtain ⟨W,ng,ip,fd,σ,q,h⟩ := words_exist e i c
    let B : cyclesOn H (wall e i μ α) (n+1) := ⟨C,b.cycle⟩
    obtain ⟨l,hl⟩ := component_ne h B (d.survives b.cycle.1 b.live)
    have eq : l = j := component_degree d.polar h (C := B) b.homogeneous hl
    subst l
    have e : value μ α θ j (lossWeight μ α j k) = ∑ l, w l := (d.loss_value _ _).trans b.value
    exact d.class_test f h (d.recover h (C := B) b.homogeneous (k := k) (by rw [e]; exact b.maximal))
      hl (d.fixed_component h (C := B) b.fixed j) b.loss e

open MeasureTheory Measure Energy

variable [MeasurableSpace G] [BorelSpace G] (vol : Measure G) [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
include vol

theorem mult_neutral (d : Setting H Y μ α θ) (f : Frame H μ α θ p w)
    (hi : Adapted.Irreducible (fullGroup H.horizontal))
    (nz : ∃ x y z, H.tensor.T x y z ≠ 0)
    {C : Chain L n} (b : Candidate H Y μ α θ (∑ l, w l) j k C) :
    globalAffinity D :=
  global_of_tests vol d.polar hi nz (.inr (d.test f b))

end QINilpotent.PaperII.WallSpectrum
