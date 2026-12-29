module

public import QINilpotent.PaperI.BoxCubic.Drop

/-! At or below total weight two, every term of the variation vanishes separately. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {r s : ℚ} {x : V}
variable [Fintype ι]
variable {A : V →ₗ[ℝ] V} {B : V ≃ₗ[ℝ] V} {p : ℚ} {y z : V}
variable {f}

theorem Drops.test (h : Drops f A) (hx : x ∈ f.layer r) (L : V →ₗ[ℝ] Z)
    (low : ∀ {s : ℚ}, s < r → ∀ w ∈ f.layer s, L w = 0) : L (A x) = 0 := by
  rw [← sum_piece f (A x),map_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  rcases lt_or_ge s r with lt|le
  · exact low lt _ (piece_mem _ _ _)
  · rw [h.layer hx hs le,map_zero]

theorem Drops.low (h : Drops f A) (hx : x ∈ f.layer r) (hy : y ∈ f.layer s) (hz : z ∈ f.layer p)
    (le : r+s+p ≤ 2) :
    f.leading.T (A x) y z + f.leading.T x (A y) z + f.leading.T x y (A z) = 0 := by
  have a : f.leading.T (A x) y z = 0 := by
    refine h.test hx ((f.leading.T.flip y).flip z) ?_
    intro k hk w hw
    change f.leading.T w y z = 0
    rw [f.leading_layers hw hy hz,ite_eq_right (by linarith)]
  have b : f.leading.T x (A y) z = 0 := by
    refine h.test hy ((f.leading.T x).flip z) ?_
    intro k hk w hw
    change f.leading.T x w z = 0
    rw [f.leading_layers hx hw hz,ite_eq_right (by linarith)]
  rw [a,b,zero_add,zero_add]
  refine h.test hz (f.leading.T x y) ?_
  intro k hk w hw
  rw [f.leading_layers hx hy hw,ite_eq_right (by linarith)]

end QINilpotent.PaperI.Geometry
