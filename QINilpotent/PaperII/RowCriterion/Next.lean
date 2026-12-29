module

public import QINilpotent.PaperII.RowCriterion.Known

/-! The lower rows enter the next equation through the polynomial
remainder in the triangular formula. A positive admissible piece
for this equation retains all previous coincidences. -/
@[expose] public section
namespace QINilpotent.PaperII.RowCriterion
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Fibres Moments Separation

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup W] [Module ℝ W]
    {J : Subgroup (E ≃ₗ[ℝ] E)} {T : Submodule ℝ (E →L[ℝ] E)}
    {d : Loss.System J T W} {a b : d.indices}
    {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {i : d.row 0 →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [MeasurableSpace G] {μ : Measure G}
    {F : G → G} {g : G → E} {u : G → d.Parameters} {s : Set G}
    {S : Finset d.indices}
    [BorelSpace G] [IsHaarMeasure μ] [SecondCountableTopology G]
    [LocallyCompactSpace G] [IsIsometricSMul G G]

theorem Problem.equation (h : Problem d H μ F g u)
    (w : Law H μ F s) (a : d.indices) (k : ∀ b ∈ S, Known d e μ F g u s b)
    (l : ∀ b : d.indices, d.height b.val < d.height a.val → b ∈ S) :
    ∃ R, Equation H μ F s (parameter d a) R (proj d a.val ∘ g) (fun x => u x a) := by
  obtain ⟨Q,p,r⟩ := partial_parameters k
  let R (y : G) := component d a (d.remainder a (Q y))
  let A := (d.row a.val).orthogonalProjectionOnto
  have t : IsPoly e R :=
    ((d.remainder_polynomial a).comp (show PolynomialMap (Q ∘ e.exp) from p)).map (component d a)
  refine ⟨R,w,h.nonsingular,A.lipschitzWith.locallyLipschitz.comp h.lip,t,?_⟩
  have q : ∀ᵐ x ∂μ, diff e i (proj d a.val ∘ g) x = (proj d a.val).comp (diff e i g x) := by
    simpa only [ContinuousLinearMap.fderiv] using!
      Admissible.chain H μ h.lip A.differentiable
  filter_upwards [h.identity,q,r] with x hx z m hx'
  have e := d.remainder_agree a (v := u x) (w := Q (F x))
    (fun b u => m hx' b (l b u))
  dsimp only [R]
  rw [z,← e,← row]
  apply LinearMap.ext
  intro v
  rw [LinearMap.comp_apply,hx]
  rfl

def Reached (d : Loss.System J T W) {i : d.row 0 →ₗ[ℝ] L} (H : Stratified e D i c)
    (μ : Measure G) (F : G → G) (g : G → E) (u : G → d.Parameters)
    (S : Finset d.indices) : Prop :=
  ∃ s, Law H μ F s ∧ 0 < μ s ∧ ∀ a ∈ S, Known d e μ F g u s a

theorem Problem.next [DecidableEq d.indices] (h : Problem d H μ F g u)
    (t : Reached d H μ F g u S) (p : Permits (Z := d.part a.val) (E := d.row a.val) H μ (parameter d a))
    (l : ∀ b : d.indices, d.height b.val < d.height a.val → b ∈ S) :
    Reached d H μ F g u (insert a S) := by
  obtain ⟨s,w,o,k⟩ := t
  obtain ⟨R,z⟩ := h.equation w a k l
  obtain ⟨B,U,i,m,r,b⟩ := advance (H := H) (Z := d.part a.val) (E := d.row a.val) (X := parameter d a)
    p (injective d a) z o
  refine ⟨U,m,r,fun j n => ?_⟩
  rcases Finset.mem_insert.mp n with rfl|v
  · exact ⟨B.P,B.Q,B.value,B.parameter,b⟩
  obtain ⟨P,Q,y,f,j⟩ := k _ v
  exact ⟨P,Q,y,f,j.mono fun _ eq h => eq (i h)⟩

end QINilpotent.PaperII.RowCriterion
