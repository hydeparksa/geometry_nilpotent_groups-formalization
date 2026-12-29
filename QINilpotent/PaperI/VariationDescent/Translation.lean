module

public import QINilpotent.PaperI.VariationDescent.Tests

/-! When the source endpoints agree, both translations are by the same model element. The third reading retains one correction. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]

variable {U : Substitution H}
variable {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι) (q : L →ₗ[ℝ] Z)
    {r t : ℕ → ℝ} {l : Ultrafilter ℕ}
variable {B : V →ₗ[ℝ] V} {u : G → V}
namespace Motion
variable [IsIsometricSMul G G] (m : Motion U l B u) {w w' : List V}

omit [IsIsometricSMul G G] [FiniteDimensional ℝ V] in
theorem reconstruct (n : ℕ) (w : List V) :
    m.model n (wordPoint H w) * m.relative n w = travel H (m.F n) w :=
  mul_inv_cancel_left _ _

theorem same_first (hw : wordPoint H w = wordPoint H w') (n : ℕ) :
    H.horizontal.p (m.relative n w) = H.horizontal.p (m.relative n w') := by
  rw [m.first_relative,m.first_relative,hw]

theorem same_second (hw : wordPoint H w = wordPoint H w') (n : ℕ) (r t : ℝ) (v : V) :
    measure₂ U f q r t (m.ε n) (m.F n) w w' v =
      project U f q r t (m.middle n w v - m.middle n w' v) := by
  rw [measure₂,← m.reconstruct n w,← m.reconstruct n w',hw,left_second _ (m.same_first hw n)]
  rfl

theorem same_third (hw : wordPoint H w = wordPoint H w') (n : ℕ) (r t : ℝ) :
    let a := m.A n (H.horizontal.p (wordPoint H w'))
    measure₃ U f q r t (m.ε n) (m.F n) w - measure₃ U f q r t (m.ε n) (m.F n) w' =
      project U f q r t (m.top n w - m.top n w' +
        (1/2:ℝ) • (m.middle n w a - m.middle n w' a)) := by
  dsimp only
  rw [measure₃,measure₃,← map_sub,← smul_sub,← m.reconstruct n w,← m.reconstruct n w',hw,
    left_third _ (m.same_first hw n),model,U.proj]
  rfl

end Motion

end QINilpotent.PaperI.Geometry.Variation
