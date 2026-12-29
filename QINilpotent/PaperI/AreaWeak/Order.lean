module

public import QINilpotent.PaperI.AreaIncoming.Theorem
public import QINilpotent.PaperI.ListKernel.Modulus
public import QINilpotent.PaperI.EstimateTests.Derivative
public import QINilpotent.PaperI.ListPair.Basic

/-! Moment bounds and lattice domination for Hilbert-valued integrals. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure

variable {X : Type*} {K : ℝ≥0∞ → ℝ} {x y : Hilbert μ}

theorem Bound.abs (h : Bound K x) : Bound K |x| := by
  refine ⟨HasMoments.congr (HasMoments.abs h.all) (Lp.coeFn_abs _).symm,fun p hp ht => ?_⟩
  rw [size,lp_ae _ (Lp.coeFn_abs x)]
  exact (lpNorm_norm (Lp.memLp x).aestronglyMeasurable p).le.trans (h.le _ hp ht)

theorem abs_cont [TopologicalSpace X] {u : X → Hilbert μ} (h : Continuous u) :
    Continuous (fun t => |u t|) :=
  h.sup h.neg

theorem abs_le_ae (h : |x| ≤ y) : ∀ᵐ ω ∂μ, |x ω| ≤ y ω := by
  filter_upwards [(Lp.coeFn_le _ _).mpr h,Lp.coeFn_abs x] with ω hi he
  exact he.ge.trans hi

variable [MeasurableSpace X] {ν : Measure X} {B : Set X} {u v : X → Hilbert μ}

theorem abs_integral_ae (hu : Integrable u ν) (hv : Integrable v ν)
    (h : ∀ᵐ z ∂ν, |u z| ≤ v z) :
    |∫ z, u z ∂ν| ≤ ∫ z, v z ∂ν := by
  refine sup_le (integral_mono_ae hu hv (h.mono fun _ hz => (le_abs_self _).trans hz)) ?_
  rw [← integral_neg]
  exact integral_mono_ae hu.neg hv (h.mono fun _ hz => (neg_le_abs _).trans hz)

theorem Bound.setIntegral [IsProbabilityMeasure μ] (hb : MeasurableSet B) (hv : ν B ≠ ∞)
    (hu : IntegrableOn u B ν) (hk : ∀ p, 0 ≤ K p) (h : ∀ z ∈ B, Bound K (u z)) :
    Bound (fun p => ν.real B*K p) (∫ z in B, u z ∂ν) := by
  have hh (p : ℝ≥0∞) (hp : 2 ≤ p) (ht : p ≠ ∞) :=
    set_moment hb hv hu (le_trans (by norm_num) hp) (hk p)
      (fun z hz => (h _ hz).all _ ht) (fun z hz => (h _ hz).le _ hp ht)
  exact ⟨all_of_large (fun p hp ht => (hh p hp ht).1),fun p hp ht => (hh p hp ht).2⟩

end QINilpotent.PaperI.Areas
