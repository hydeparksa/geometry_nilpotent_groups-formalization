module

public import QINilpotent.PaperI.CutIntegral.Admissible
public import Mathlib.Algebra.Lie.Engel

/-! The closed generators are skew on pairs of differentiable vectors and commute with every cut. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E}
namespace Action
variable {a : L} {x x' y y' : E}

theorem HasD.add (h : S.HasD e a x x') (k : S.HasD e a y y') :
    S.HasD e a (x+y) (x'+y') := by
  unfold HasD at *
  simp_rw [map_add]
  exact h.fun_add k

theorem HasD.sub (h : S.HasD e a x x') (k : S.HasD e a y y') :
    S.HasD e a (x-y) (x'-y') := by
  unfold HasD at *
  simp_rw [map_sub]
  exact h.fun_sub k

theorem HasD.smul (h : S.HasD e a x x') (r : ℝ) :
    S.HasD e a (r • x) (r • x') := by
  unfold HasD at *
  simp_rw [map_smul (S.T _)]
  exact h.const_smul _

theorem HasD.zero (a : L) : S.HasD e a 0 0 := by
  unfold HasD
  simp only [map_zero]
  exact hasDerivAt_const _ _

theorem HasD.skew (h : S.HasD e a x x') (k : S.HasD e a y y') :
    ⟪x',y⟫ = -⟪x,y'⟫ := by
  unfold HasD at *
  have hh := h.inner ℝ k
  simp only [zero_smul,e.zero,S.one,S.iso] at hh
  exact eq_neg_of_add_eq_zero_right (hh.unique (hasDerivAt_const _ _))

theorem HasD.proj [CompleteSpace E] (h : S.HasD e a x x') (M : Space S) :
    S.HasD e a (M.P x) (M.P x') := by
  unfold HasD at *
  simp_rw [← M.comm]
  exact M.P.hasFDerivAt.comp_hasDerivAt _ h

theorem smooth_proj [CompleteSpace E] (h : S.Smooth e x) (M : Space S) :
    S.Smooth e (M.P x) := by
  unfold Smooth
  simp_rw [← M.comm]
  exact M.P.contDiff.comp h

theorem d_proj [CompleteSpace E] (law : smoothLaw e) (h : S.Smooth e x) (M : Space S) :
    S.D e a (M.P x) = M.P (S.D e a x) :=
  HasDerivAt.unique ((smooth_proj h M).hasD law a) ((h.hasD law a).proj M)

end Action

end QINilpotent.PaperI.Cuts
