module

public import QINilpotent.PaperI.BoxCubic.Low

/-! Apply the cubic tests to inverse images under the limiting block. This avoids any test of kernel preservation at weight two. -/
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

def AboveTest (B : V ≃ₗ[ℝ] V) (A : V →ₗ[ℝ] V) : Prop :=
  ∀ {r s p : ℚ} {x y z : V}, x ∈ f.layer r → y ∈ f.layer s → z ∈ f.layer p → 2 < r+s+p →
    f.leading.T (A x) (B y) (B z) + f.leading.T (B x) (A y) (B z) +
      f.leading.T (B x) (B y) (A z) = 0

variable {f}

theorem AboveTest.change (t : AboveTest f B A) (b : BlockIso f B) (h : Drops f A)
    (hx : x ∈ f.layer r) (hy : y ∈ f.layer s) (hz : z ∈ f.layer p) :
    f.leading.T (A (B.symm x)) y z + f.leading.T x (A (B.symm y)) z +
      f.leading.T x y (A (B.symm z)) = 0 := by
  rcases le_or_gt (r+s+p) 2 with le|gt
  · exact (h.comp b.inv).low hx hy hz le
  · simpa only [LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply] using
      t (b.inv _ _ hx) (b.inv _ _ hy) (b.inv _ _ hz) gt

end QINilpotent.PaperI.Geometry
