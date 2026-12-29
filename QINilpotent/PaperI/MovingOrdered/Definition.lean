module

public import QINilpotent.PaperI.MovingFlag.Chord

/-! Which products of first-layer coordinates must have deterministic expectation. Only the final output row is unrestricted. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {K : Type*} [MeasurableSpace K] (σ : Measure K) (A : K → Module.End ℝ V)

def OrderedRows {l : ℕ} (w : Fin l → ι) (p : Fin l → Dual ℝ V) : Prop :=
  ∀ i j, i < j → ∃ k, p i = row f k ∧ f.w k ≤ f.w (w j)

def OrderMoments : Prop :=
  ∀ {l : ℕ} (w : Fin l → ι) (p : Fin l → Dual ℝ V), OrderedRows f w p →
    (∫ k, ∏ i, p i (A k (f.e (w i))) ∂σ) = ∏ i, p i (f.e (w i))

def Triangular (a : Module.End ℝ V) : Prop :=
  ∀ i j, f.w i ≤ f.w j → row f i (a (f.e j)) = row f i (f.e j)

end QINilpotent.PaperI.Moving
