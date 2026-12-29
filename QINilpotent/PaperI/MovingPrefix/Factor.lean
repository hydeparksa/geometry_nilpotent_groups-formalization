module

public import QINilpotent.PaperI.MovingPrefix.Operations
public import QINilpotent.PaperI.MovingRaise.Power

/-! Multiplication by a coordinate of the relative change preserves the admissibility threshold. The deterministic inverse only lowers the output weights used in this expansion. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {K : Type*} [MeasurableSpace K] (σ : Measure K) (A : K → Module.End ℝ V)

variable [TopologicalSpace K]
variable {f σ A} {s t : WithTop ℚ} {u v : K → ℝ} {a b : ℝ}

variable [FiniteDimensional ℝ V] (c : ∀ x, Continuous (fun k => A k x))

variable [CompactSpace K] [BorelSpace K] [IsProbabilityMeasure σ] [Fintype ι]
    {J U : Module.End ℝ V} (proj : Projects f J) (tri : Triangular f U)

namespace Prefix

include c tri

theorem upper (h : Prefix f σ A s u a) (j : ι) (ge : s ≤ (f.w j : WithTop ℚ))
    (le : s ≤ t) (i : ι) (hi : (f.w i : WithTop ℚ) ≤ t) :
    Prefix f σ A t (fun k => u k * row f i (U (A k (f.e j)))) (a * row f i (U (f.e j))) := by
  let d (m : ι) := row f i (U (f.e m))
  have eq (x : V) : row f i (U x) = ∑ m, row f m x * d m :=
    rows_expand f ((row f i).comp U) (fun y hy => row_zero f i (tri.common hy)) x
  simp only [eq,Finset.mul_sum,← mul_assoc]
  apply Prefix.sum c
  intro m
  rcases le_or_gt (f.w m) (f.w i) with hm|hm
  · exact (h.append c j ge le (row f m) (.inr ⟨m,rfl,(WithTop.coe_le_coe.mpr hm).trans hi⟩)).scale (d m)
  · have zero : d m = 0 := tri.vanish hm
    simpa only [zero,mul_zero] using (h.mono le).scale 0

include proj

theorem relative (h : Prefix f σ A s u a) (j : ι) (ge : s ≤ (f.w j : WithTop ℚ))
    (le : s ≤ t) (p : Dual ℝ V) (hp : Readable f t p) :
    Prefix f σ A t (fun k => u k * p (changeBy J U (A k) (f.e j)))
      (a * p (changeBy J U 1 (f.e j))) := by
  have he : Prefix f σ A t (fun k => u k * p (J (U (A k (f.e j)))))
      (a * p (J (U (f.e j)))) := by
    rcases hp with rfl | ⟨i,rfl,hi⟩
    · exact h.append c j ge le (p.comp (J.comp U)) (.inl rfl)
    · simp only [proj.row_eq]
      exact h.upper c tri j ge le i hi
  simp only [changeBy_apply,one_apply_eq_self,map_sub,mul_sub]
  exact he.sub c ((h.mono le).scale _)

end Prefix

end QINilpotent.PaperI.Moving
