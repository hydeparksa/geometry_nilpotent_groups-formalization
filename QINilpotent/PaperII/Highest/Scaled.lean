module

public import QINilpotent.PaperII.Projection.Conclusion
public import QINilpotent.PaperII.Reduction.Minimal

/-! The full loss filtration has one root space per
active row. Its parameter map is precisely the restriction of
the lowering operator to the highest space. -/
@[expose] public section
namespace QINilpotent.PaperII.HighestSpace
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Flow
open QINilpotent.PaperII.Planes Variation MatrixGroup Orbit RowCriterion Retract Adapted Roots
open QINilpotent.PaperII.Span Parabolic Reduction
open scoped RealInnerProductSpace InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}

theorem row_scaled (p : Generated G D μ) (u : TopWeight D μ)
    (s : Separates D (hWeights T)) (a : (Loss.full p.toChamber u s).indices)
    (h : (Loss.full p.toChamber u s).part a.val ≠ ⊥) :
    Projection.Scaled (parameter (Loss.full p.toChamber u s) a) := by
  let d := Loss.full p.toChamber u s
  have t := Loss.full_top p.toChamber u s
  have r := (Loss.full_parameter p.toChamber u s a).mp h
  have act := Loss.full_active p.toChamber u s r
  intro z n
  have v : z.val ≠ 0 := fun q => n (Subtype.ext q)
  have f : z.val ∈ rootSpace G T (-a.val) := act.le z.property
  refine ⟨frob z.val z.val * μ (sharp T a.val),mul_pos (frob_pos v) r.2,fun x => ?_⟩
  have m : x.val ∈ hSpace T μ := t.le x.property
  have b := p.torus.red_norm p.closed p.polar r.1.1 f m (fun _ q => p.highest.kills q m)
  change ‖(parameter d a z x).val‖ ^ 2 = _
  rw [parameter_apply]
  exact b.2

end QINilpotent.PaperII.HighestSpace
