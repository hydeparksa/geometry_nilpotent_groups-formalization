module

public import QINilpotent.PaperI.HessianList.Regular

/-! The comparison data used on a list after choosing one scalar third coordinate. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry

variable {Ω G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ExpChart H M}
    {N : Submodule ℝ M} {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X : L}
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} {S : Action G (Hilbert μ)}

structure Potential (S : Action G (Hilbert μ)) (T : Triple U ℝ) where
  P : Spatial S
  strong : S.Strong
  x : G → U
  f : G → Ω → U
  k : U → G → Ω → ℝ
  M : G → Ω → ℝ
  first : Varies μ f
  second : ∀ i, Varies μ (k i)
  third : Varies μ M
  add : ∀ g h, f (g*h) =ᵐ[μ] fun ω => f g ω + f h (P.shift g ω)
  rebase : ∀ i g h, k i (g*h) =ᵐ[μ] fun ω =>
    k i g ω + k i h (P.shift g ω) +
      T.T i (f g ω) (x h + (1/2 : ℝ) • f h (P.shift g ω))

structure Coefficients (Ω U : Type*) [AddCommGroup U] [Module ℝ U] where
  i : U
  v : Ω → U
  lower : U → Ω → ℝ
  c : Ω → ℝ
  l : Ω → Dual ℝ U

namespace Potential
variable (R : Potential S T) (A : Coefficients Ω U)

noncomputable def main (i : U) (g : G) (ω : Ω) :=
  -R.k i g ω + T.T (R.f g ω) (R.f g ω) i / 2

noncomputable def error (g : G) (ω : Ω) :=
  let η := R.P.shift g ω
  A.c η + A.l η (R.f g ω) + T.T (R.f g ω) (R.f g ω) (A.v η) / 3

noncomputable def interior (i : U) (g : G) (ω : Ω) :=
  let η := R.P.shift g ω
  (-T.T i (R.f g ω) A.i) + T.T (R.f g ω) (A.v η) i - A.lower i η

noncomputable def kVelocity (i : U) (g : G) (ω : Ω) :=
  let η := R.P.shift g ω
  A.lower i η + T.T i (R.f g ω) (A.i + (1/2 : ℝ) • A.v η)

end Potential

end QINilpotent.PaperI.Powers
