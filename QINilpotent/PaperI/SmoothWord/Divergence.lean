module

public import QINilpotent.PaperI.SmoothWord.Weights
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! The error kernel is a divergence supported on the original compact set. -/
@[expose] public section
namespace QINilpotent.PaperI.Window
open Module Set
open Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {c : ℕ} (C : CentralFiltration e c)

namespace Frame.Kernel
variable {n : ℕ} {F : Frame e n} (K : F.Kernel)

noncomputable def partialAt (x : L) (i : Fin n) (z : Params n) :=
  fderiv ℝ (K.b x i) z (unit i)

noncomputable def div (x : L) (z : Params n) := ∑ i, K.partialAt x i z

theorem partial_off (x : L) (i : Fin n) {z : Params n} (hz : z ∉ tsupport K.φ) :
    K.partialAt x i z = 0 := by
  rw [partialAt,(K.b_off x i hz).fderiv_eq]
  simp

theorem div_off (x : L) {z : Params n} (hz : z ∉ tsupport K.φ) : K.div x z = 0 :=
  Finset.sum_eq_zero fun i _ => K.partial_off x i hz

theorem support_div (x : L) : Function.support (K.div x) ⊆ tsupport K.φ :=
  Function.support_subset_iff'.mpr fun _ => K.div_off x

theorem compact_div (x : L) : HasCompactSupport (K.div x) :=
  HasCompactSupport.of_support_subset_isCompact K.compact (K.support_div x)

theorem compact_b (x : L) (i : Fin n) : HasCompactSupport (K.b x i) :=
  HasCompactSupport.of_support_subset_isCompact K.compact
    (Function.support_subset_iff'.mpr fun _ h => (K.b_off x i h).eq_of_nhds)

theorem compact_partial (x : L) (i : Fin n) : HasCompactSupport (K.partialAt x i) :=
  HasCompactSupport.of_support_subset_isCompact K.compact
    (Function.support_subset_iff'.mpr fun _ => K.partial_off x i)

include C

theorem partial_cont (x : L) (i : Fin n) : Continuous (K.partialAt x i) :=
  ((K.b_smooth C x i).continuous_fderiv (by simp)).clm_apply continuous_const

theorem div_cont (x : L) : Continuous (K.div x) := by
  unfold div
  exact continuous_finsetSum _ fun i _ => K.partial_cont C x i

end Frame.Kernel

end QINilpotent.PaperI.Window
