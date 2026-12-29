module

public import QINilpotent.PaperI.NetWords.Padding

/-! The constraints are imposed on the actual words. The base range includes any fixed polynomial bound on its logarithm as the complexity grows. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {A T V : Type*} [Group A] [TopologicalSpace A]
    [NormedAddCommGroup T] [NormedSpace ℝ T] (a : ExpChart A T)
    [NormedAddCommGroup V] {W : List V → List V → Prop}

structure WordTest (A : Type*) (W : List V → List V → Prop) where
  r : ℝ
  b : A
  w : List V
  v : List V
  left : wordCost w ≤ r
  right : wordCost v ≤ r
  valid : W w v

namespace WordTest

def domain (n : ℕ) (H : ℝ) : Set (WordTest A W) :=
  {z | H ≤ z.r ∧ z.r ≤ H^4 ∧ ‖a.exp.symm z.b‖ ≤ H^(n+4) ∧ z.w.length ≤ n ∧ z.v.length ≤ n}

noncomputable def code (n : ℕ) (z : WordTest A W) :
    T × (Fin n → V) × (Fin n → V) := (a.exp.symm z.b,pad n z.w,pad n z.v)

theorem code_size (n : ℕ) :
    ∀ᶠ H : ℝ in atTop, ∀ z ∈ domain a (W := W) n H, ‖code a n z‖ ≤ H^(n+4) := by
  filter_upwards [eventually_ge_atTop (1:ℝ)] with H hH z hz
  have hr := hz.2.1.trans (pow_le_pow_right₀ hH (by omega : 4 ≤ n+4))
  rw [code,Prod.norm_def,Prod.norm_def]
  exact max_le hz.2.2.1 (max_le ((pad_norm n z.w).trans (z.left.trans hr))
    ((pad_norm n z.v).trans (z.right.trans hr)))

end WordTest

end QINilpotent.PaperI.Geometry
