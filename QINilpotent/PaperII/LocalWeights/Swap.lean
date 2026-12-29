module

public import QINilpotent.PaperII.LocalWeights.Recover

/-! For the local signed image measure, zero derivatives give
proportionality to volume. Reuse the compactly supported primitives
from the proof of the finite type criterion. -/
@[expose] public section
namespace QINilpotent.PaperII.LocalWeights
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {h : E → W} {k : ℝ≥0} {x : E} {y : W} {r R : ℝ} {a b χ : E → ℝ} {φ ψ : W → ℝ}
variable {η : ContDiffBump x} {C : ℝ}
variable [MeasurableSpace W] [BorelSpace W] {ν : Measure W} [IsAddHaarMeasure ν]

def Stationary (μ : Measure E) (η : ContDiffBump x) (h : E → W)
    (a : E → ℝ) (R : ℝ) : Prop :=
  ∀ φ : W → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ closedBall (h x) (2*R) →
    ∀ v, sample μ η h a (fun y => fderiv ℝ φ y v) = 0

def Small (y : W) (R : ℝ) (φ : W → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ ball y R

omit [MeasurableSpace W] [BorelSpace W] in
theorem Small.compact (t : Small y R φ) : HasCompactSupport φ :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
    (t.2.trans ball_subset_closedBall)

theorem swap_formula (ν : Measure W) [IsAddHaarMeasure ν]
    (p : Small y R φ) (q : Small y R ψ) (w : W) :
    let b := finBasis ℝ W
    let m := fun φ ψ => ∑ j, fderiv ℝ (Weak.flux ν y φ ψ (b.coord j)) w (b j)
    m φ ψ - m ψ φ = (∫ z, φ z ∂ν) * ψ w - (∫ z, ψ z ∂ν) * φ w := by
  dsimp only
  rw [Weak.flux_divergence ν p.1 q.1 q.compact,Weak.flux_divergence ν q.1 p.1 p.compact]
  have z : (∫ t, ψ t * φ (w+y-t) ∂ν) = ∫ t, φ t * ψ (w+y-t) ∂ν := by
    simpa only [sub_sub_cancel,mul_comm (ψ _)] using
      (integral_sub_left_eq_self (fun t => ψ t * φ (w+y-t)) ν (w+y)).symm
  rw [z]
  abel

theorem Stationary.flux (t : Stationary μ η h a R) (ν : Measure W) [IsAddHaarMeasure ν]
    (b : Bounded a) (l : Continuous h) (p : Small (h x) R φ) (q : Small (h x) R ψ) :
    let e := finBasis ℝ W
    let f := fun y => ∑ j, fderiv ℝ (Weak.flux ν (h x) φ ψ (e.coord j)) y (e j)
    Continuous f ∧ sample μ η h a f = 0 := by
  intro e f
  let F (j) := Weak.flux ν (h x) φ ψ (e.coord j)
  let d (j) (y) := fderiv ℝ (F j) y (e j)
  have s (j) : ContDiff ℝ ∞ (F j) := Weak.flux_smooth ν p.1 q.1 q.compact _ _
  have c (j) : Continuous (d j) := ((s j).continuous_fderiv (by simp)).clm_apply continuous_const
  refine ⟨continuous_finsetSum _ (fun j _ => c j),?_⟩
  have eq (z) : a z * localise η h f z = ∑ j, a z * localise η h (d j) z := by
    simp only [localise,f,d,F,Finset.mul_sum]
  unfold sample
  simp_rw [eq]
  rw [integral_finsetSum _ (fun j _ => b.mul_int (localise_int η l (c j)))]
  exact Finset.sum_eq_zero fun j _ => t _ (s j) (Weak.flux_support ν p.2 q.2 _) (e j)

omit [MeasurableSpace W] [BorelSpace W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] in
theorem sub (b : Bounded a) (l : Continuous h) (s : Continuous φ) (t : Continuous ψ) :
    sample μ η h a (fun z => φ z - ψ z) = sample μ η h a φ - sample μ η h a ψ := by
  unfold sample
  rw [← integral_sub (b.mul_int (localise_int η l s)) (b.mul_int (localise_int η l t))]
  simp only [localise,mul_sub]

omit [MeasurableSpace W] [BorelSpace W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [BorelSpace E] [IsAddHaarMeasure μ] [NormedAddCommGroup W] in
theorem scale (r : ℝ) :
    sample μ η h a (fun z => r * φ z) = r * sample μ η h a φ := by
  unfold sample
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z => by unfold localise; ring)

theorem Stationary.swap (t : Stationary μ η h a R) (ν : Measure W) [IsAddHaarMeasure ν]
    (b : Bounded a) (l : Continuous h) (p : Small (h x) R φ) (q : Small (h x) R ψ) :
    (∫ z, φ z ∂ν) * sample μ η h a ψ = (∫ z, ψ z ∂ν) * sample μ η h a φ := by
  obtain ⟨cf,u⟩ := t.flux ν b l p q
  obtain ⟨cg,v⟩ := t.flux ν b l q p
  have r := sub (μ := μ) (η := η) b l cf cg
  rw [u,v,sub_self] at r
  have f := funext (swap_formula ν p q)
  rw [f,sub (φ := fun w => (∫ z, φ z ∂ν) * ψ w)
    (ψ := fun w => (∫ z, ψ z ∂ν) * φ w) b l (continuous_const.mul q.1.continuous)
    (continuous_const.mul p.1.continuous),scale,scale] at r
  exact sub_eq_zero.mp r

end QINilpotent.PaperII.LocalWeights
