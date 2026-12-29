module

public import QINilpotent.PaperII.LocalWeights.Swap

/-! At a regular point there is a source cutoff with a lower distance
bound. Take one target window small enough to avoid its transition
region and a test there with nonzero signed mass. -/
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

open Asymptotics

def Law (μ : Measure E) (h : E → W) (a : E → ℝ) : Prop :=
  ∀ {x : E} (η : ContDiffBump x) {C R : ℝ}, 0 < C → Lower η h C →
    C * (2*R) < η.rIn → Stationary μ η h a R

omit [MeasurableSpace E] [BorelSpace E] in
theorem lower (p : DifferentiableAt ℝ h x) (j : Function.Injective (fderiv ℝ h x)) :
    ∃ (η : ContDiffBump x) (C : ℝ), 0 < C ∧ Lower η h C := by
  let L := fderiv ℝ h x
  obtain ⟨A,t⟩ := L.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr j)
  have a : (fun y => y - x) =O[𝓝 x] fun y => L (y - x) := by
    refine isBigO_iff.mpr ⟨‖A.toContinuousLinearMap‖,Eventually.of_forall fun y => ?_⟩
    have e : A.toContinuousLinearMap (L (y-x)) = y-x := LinearMap.congr_fun t _
    simpa only [e] using A.toContinuousLinearMap.le_opNorm (L (y-x))
  have b : (fun y => h y - h x) ~[𝓝 x] fun y => L (y - x) :=
    p.hasFDerivAt.isLittleO.trans_isBigO a
  obtain ⟨C,c,d⟩ := (a.trans b.isBigO_symm).exists_pos
  obtain ⟨r,u,v⟩ := Metric.nhds_basis_closedBall.mem_iff.mp d.bound
  let η : ContDiffBump x := ⟨r/2,r,by positivity,half_lt_self u⟩
  refine ⟨η,C,c,fun z m => ?_⟩
  rw [η.tsupport_eq] at m
  rw [dist_eq_norm,dist_eq_norm]
  exact v m

omit [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem small_probes (y : W) (k : ℝ≥0) (r : 0 < R) :
    ∀ᶠ n in atTop, Small y R (probe y k n) := by
  have t : Tendsto (fun n => (probe y k n).rOut) atTop (𝓝 0) := by
    simpa [probe] using (((tendsto_nhdsWithin_iff.mp shrink).1.const_mul (k+1:ℝ)).const_mul 2)
  filter_upwards [t.eventually (gt_mem_nhds r)] with n hn
  refine ⟨(probe y k n).contDiff,?_⟩
  rw [ContDiffBump.tsupport_eq]
  exact closedBall_subset_ball hn

theorem window (p : LipschitzWith k h) (d : DifferentiableAt ℝ h x)
    (j : Function.Injective (fderiv ℝ h x)) (t : Typical μ a x) (b : Bounded a) (n : a x ≠ 0) :
    ∃ (η : ContDiffBump x) (C R : ℝ) (ψ : ContDiffBump (h x)), 0 < C ∧ Lower η h C ∧
      0 < R ∧ C * (2*R) < η.rIn ∧ Small (h x) R ψ ∧ sample μ η h a ψ ≠ 0 := by
  obtain ⟨η,C,c,u⟩ := lower d j
  obtain ⟨R,r,s⟩ : ∃ R : ℝ, 0 < R ∧ C * (2*R) < η.rIn := by
    refine ⟨η.rIn / C / 4,by have := η.rIn_pos; positivity,?_⟩
    rw [← mul_assoc,mul_div_assoc' _ _ (4:ℝ)]
    field_simp
    linarith [η.rIn_pos]
  obtain ⟨m,e,f⟩ := ((small_probes (h x) k r).and
    ((recover t b p u c).eventually (eventually_ne_nhds n))).exists
  exact ⟨η,C,R,_,c,u,r,s,e,fun z => f (by rw [z,zero_div])⟩

theorem compare (p : LipschitzWith k h) (c : 0 < C) (u : Lower η h C)
    (r : 0 < R) (s : C * (2*R) < η.rIn) {ψ : ContDiffBump (h x)} (q : Small (h x) R ψ)
    (m : Law μ h a) (l : Law μ h b) (t : Typical μ a x) (v : Typical μ b x)
    (ha : Bounded a) (hb : Bounded b) :
    sample μ η h a ψ * b x = sample μ η h b ψ * a x := by
  let : MeasurableSpace W := borel W
  have : BorelSpace W := ⟨rfl⟩
  let ν : Measure W := Measure.addHaar
  refine tendsto_nhds_unique_of_eventuallyEq
    ((recover v hb p u c).const_mul _) ((recover t ha p u c).const_mul _) ?_
  filter_upwards [small_probes (h x) k r] with n e
  rw [← mul_div_assoc,← mul_div_assoc]
  apply congrArg (· / _)
  apply mul_left_cancel₀ (ψ.integral_pos (μ := ν)).ne'
  have A := (m η c u s).swap ν ha p.continuous e q
  have B := (l η c u s).swap ν hb p.continuous e q
  rw [mul_left_comm,← B,mul_left_comm _ (sample μ η h b ψ),← A]
  ring

end QINilpotent.PaperII.LocalWeights
