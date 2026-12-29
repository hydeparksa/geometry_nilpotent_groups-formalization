module

public import QINilpotent.PaperII.Reduction.Sides

/-! A nonzero real lowering parameter is detected by either
summand. This is precisely the hypothesis of red:separate,
including when either summand is a line. -/
@[expose] public section
namespace QINilpotent.PaperII.Reduction
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Flow
open QINilpotent.PaperII.Planes Variation MatrixGroup Orbit RowCriterion Retract Adapted Roots
open QINilpotent.PaperII.Span Parabolic Separation
open scoped RealInnerProductSpace InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}

theorem blocks (p : Generated G D μ) (u : TopWeight D μ)
    (s : Separates D (hWeights T)) (k : x ≠ 0) (m : x ∈ E)
    (w : Orbit.cyclic G E ≠ ⊤) (a : (Loss.full p.toChamber u s).indices)
    (h : (Loss.full p.toChamber u s).part a.val ≠ ⊥) :
    let d := Loss.full p.toChamber u s
    Blocks (parameter d a) (cut (Orbit.cyclic G E) (d.row 0))
      (cut (Orbit.cyclic G E) (d.row a.val)) := by
  let d := Loss.full p.toChamber u s
  have t := Loss.full_top p.toChamber u s
  have r := (Loss.full_parameter p.toChamber u s a).mp h
  have act := Loss.full_active p.toChamber u s r
  have root (z : d.part a.val) : z.val ∈ rootSpace G T (-a.val) := act.le z.property
  refine ⟨?_,disjoint _ _,?_,?_⟩
  · rw [t]
    exact spans p.toChamber E μ
  · intro j z v b
    change (parameter d a z v).val ∈ side _ j
    rw [parameter_apply]
    exact preserves p.toChamber E j (root z).1 _ b
  intro j z l
  obtain ⟨y,q,a',n⟩ := hits p k m w j
  let v : d.row 0 := ⟨y,t.ge q⟩
  have e := congrArg Subtype.val (l v a')
  rw [parameter_apply] at e
  apply Subtype.ext
  by_contra b
  exact p.move p.highest r (root z) b q n e

end QINilpotent.PaperII.Reduction
