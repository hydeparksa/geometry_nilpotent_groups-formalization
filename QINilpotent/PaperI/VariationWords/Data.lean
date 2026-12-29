module

public import QINilpotent.PaperI.VariationSegment.Third

/-! Small deformations of horizontal linear maps. The assumptions allow the individual Lipschitz constants to diverge. -/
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
variable {U : Substitution H} {l : Ultrafilter ℕ} {B : V →ₗ[ℝ] V} {u : G → V}

structure Motion (U : Substitution H) (l : Ultrafilter ℕ) (B : V →ₗ[ℝ] V) (u : G → V) where
  ε : ℕ → ℝ
  A : ℕ → V →ₗ[ℝ] V
  F : ℕ → G → V
  g : ℕ → G → V
  pos : ∀ n, 0 < ε n
  small : Tendsto ε (l : Filter ℕ) (𝓝 0)
  columns : ∀ v, Tendsto (fun n => A n v) (l : Filter ℕ) (𝓝 (B v))
  point : ∀ x, Tendsto (fun n => g n x) (l : Filter ℕ) (𝓝 (u x))
  lip : ∀ n, ∃ K, LipschitzWith K (F n)
  base : ∀ n, F n 1 = 0
  expansion : ∀ n x, F n x = A n (H.horizontal.p x) + ε n • g n x
  holder : ∀ R : ℝ, ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in (l : Filter ℕ),
    ∀ {x y : G}, dist 1 x ≤ R → dist 1 y ≤ R → dist (g n x) (g n y) ≤ K * dist x y^(2/3:ℝ)

namespace Motion
variable (m : Motion U l B u)

noncomputable def model (n : ℕ) (x : G) := U.act (m.A n) x

noncomputable def relative (n : ℕ) (w : List V) :=
  (m.model n (wordPoint H w))⁻¹ * travel H (m.F n) w

noncomputable def middle (n : ℕ) (w : List V) :=
  second H.truncation (m.ε n) (m.relative n w)

noncomputable def top (n : ℕ) (w : List V) :=
  third H.truncation (m.ε n) (m.relative n w)

noncomputable def curve (n : ℕ) (w : List V) (v : V) (t : ℝ) :=
  travel H (m.F n) ((t • v) :: w)

noncomputable def first (n : ℕ) (w : List V) (v : V) (t : ℝ) :=
  m.g n (wordPoint H ((t • v) :: w))

end Motion

end QINilpotent.PaperI.Geometry.Variation
