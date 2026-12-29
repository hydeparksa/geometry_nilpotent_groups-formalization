module

public import QINilpotent.PaperI.HessianSlow.Primitive

/-! The scalar identities for integration by parts. Only the two inner entries of the tensor need to vanish together. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {Ω G L U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X Y : L} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {S : Action G (Hilbert μ)} {R : Potential S T} {A B : Coefficients Ω U}
variable {σ : DyadicLaw G} {D E : Submodule ℝ U} {ε : ℝ} {y : U}

theorem off_middle (h : Vanishes T ⊤ D D) (hy : y ∈ D) (x v : U) :
    T.T x v y = T.T x (outside D v) y := by
  have he := h x Submodule.mem_top _ (inside D v) y hy
  rwa [map_sub,LinearMap.sub_apply,sub_eq_zero] at he

theorem off_common_left (h : E ≤ T.common) (x v y : U) :
    T.T x v y = T.T (outside E x) v y := by
  have he := T.mem_first.mp (T.common_le_first (h (inside E x))) v y
  rwa [map_sub,LinearMap.sub_apply,LinearMap.sub_apply,sub_eq_zero] at he

theorem off_common_mid (h : E ≤ T.common) (x v y : U) :
    T.T x v y = T.T x (outside E v) y := by
  have he := T.middle_zero (h (inside E v)) x y
  rwa [map_sub,LinearMap.sub_apply,sub_eq_zero] at he

theorem split_cubic (h : Vanishes T ⊤ D D) (x v : U) :
    T.T x x v - T.T x x (outside D v) =
      T.T x (outside D x) (v - outside D v) := by
  rw [← map_sub,off_middle h (inside D v)]

theorem split_error (h : Vanishes T ⊤ D D) (x v : U) (t : ℝ) :
    t + T.T x x v / 3 - (T.T v x (outside D x) + T.T x v (outside D x) +
        T.T x x (outside D v)) / 3 =
      t + (T.T x (outside D x) (v - outside D v) - T.T v x (outside D x) -
        T.T x v (outside D x)) / 3 := by
  rw [← split_cubic h]
  ring

end QINilpotent.PaperI.Powers
