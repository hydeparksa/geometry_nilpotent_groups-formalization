module

public import QINilpotent.PaperI.ScaleSmall.Moments
public import Mathlib.Analysis.Convex.Integral

/-! Moment balls are closed and convex in the Hilbert space, by Fatou and Minkowski. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff Pointwise

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] {S : Action G (Hilbert μ)}

def Level (μ : Measure Ω) (p : ENNReal) (M : ℝ) :=
  {x : Hilbert μ | eLpNorm x p μ ≤ ENNReal.ofReal M}

variable {p : ENNReal} {M : ℝ} {x : Hilbert μ}

theorem mem_level (h : MemLp x p μ) : x ∈ Level μ p (size p x) :=
  (ofReal_lpNorm h).symm.le

theorem level_le (h : x ∈ Level μ p M) (hm : 0 ≤ M) : size p x ≤ M := by
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans (ENNReal.toReal_ofReal hm).le

theorem level_finite [IsFiniteMeasure μ] (h : x ∈ Level μ p M) : MemLp x p μ :=
  memLp_iff_eLpNorm_of_isFiniteMeasure.mpr (lt_of_le_of_lt h ENNReal.ofReal_lt_top)

theorem level_closed : IsClosed (Level μ p M) := by
  apply IsSeqClosed.isClosed
  intro u x hu hx
  obtain ⟨a,_,ha⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
  apply (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (f := fun i => u (a i)) (p := p) (fun _ => (Lp.memLp _).aestronglyMeasurable)
    x (Lp.memLp x).aestronglyMeasurable ha).trans
  exact (liminf_le_limsup).trans (limsup_le_of_le (h := Eventually.of_forall fun i => hu (a i)))

theorem level_convex (hp : 1 ≤ p) : Convex ℝ (Level μ p M) := by
  intro x hx y hy a b ha hb he
  have sm (r : ℝ) (hr : 0 ≤ r) (z : Hilbert μ) (hz : z ∈ Level μ p M) :
      eLpNorm (↑↑(r • z) : Ω → ℝ) p μ ≤ ENNReal.ofReal r * ENNReal.ofReal M := by
    rw [eLpNorm_congr_ae (Lp.coeFn_smul _ _),eLpNorm_const_smul,← ofReal_norm,
      Real.norm_of_nonneg hr]
    exact mul_le_mul_right hz _
  change eLpNorm _ p μ ≤ _
  rw [eLpNorm_congr_ae (Lp.coeFn_add _ _)]
  refine (eLpNorm_add_le hp).trans ((add_le_add (sm a ha x hx) (sm b hb y hy)).trans ?_)
  rw [← add_mul,← ENNReal.ofReal_add ha hb,he,ENNReal.ofReal_one,one_mul]

end QINilpotent.PaperI.Scaling
