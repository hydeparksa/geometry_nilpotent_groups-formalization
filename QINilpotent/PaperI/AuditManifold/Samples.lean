module

public import QINilpotent.PaperI.AuditExamples.Strips
public import QINilpotent.PaperI.AuditThreshold.Sharp
public import QINilpotent.PaperI.AuditRiemannian.Theorem

/-! The Heisenberg examples with a fixed smooth Riemannian metric. Only the common metric constants change. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set
open Filter Topology MeasureTheory Cuts Mark PaperII.Weak Scaling Hull Paths
open Bundle Manifold
open scoped RealInnerProductSpace NNReal Manifold ContDiff

noncomputable local instance : MetricSpace H := Riemann.riemannianMetric e Heis.smooth
local instance : IsIsometricSMul H H := Riemann.isometric e Heis.smooth
noncomputable local instance : ChartedSpace V H := Riemann.atlas e
local instance : LieGroup 𝓘(ℝ,V) ∞ H := Riemann.lie e Heis.smooth
noncomputable local instance : RiemannianBundle (fun x : H => TangentSpace 𝓘(ℝ,V) x) :=
  Riemann.riemannianBundle e Heis.smooth

theorem riemannian_geometry :
    LieGroup 𝓘(ℝ,V) ∞ H ∧ IsIsometricSMul H H ∧
    IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : H => TangentSpace 𝓘(ℝ,V) x) ∧
    IsRiemannianManifold 𝓘(ℝ,V) H :=
  ⟨inferInstance,inferInstance,Riemann.smooth e smooth,Riemann.riemannian e smooth⟩

namespace Family
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {T : System μ} (P : Family T) (hj : Measurable (Function.uncurry T.shift))

theorem common_bi :
    ∃ B : ℝ≥0, 1 ≤ B ∧ ∀ o, LipschitzWith B (P.u o) ∧ AntilipschitzWith B (P.u o) ∧
      Function.Surjective (P.u o) := by
  obtain ⟨B,h⟩ := Riemann.compare e smooth
  have hp := zero_le_one.trans h.unit
  have hk := zero_le_one.trans P.unit
  refine ⟨(B*P.K*B).toNNReal,?_,fun o => ?_⟩
  · rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ (by positivity),NNReal.coe_one]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h.unit P.unit) h.unit
  obtain ⟨u,v⟩ := h.bi e (P.bi o)
  exact ⟨u,v,(P.bi o).surj⟩

noncomputable def riemannianHull : RegularHull μ e e where
  shift := T.asShift hj
  map := P.u
  joint := measurable_uncurry_of_continuous_of_measurable (u := fun g o => P.u o g)
    (fun o => (P.frame o).smooth.cont) P.measurable
  based := P.based
  cocycle o g k := P.rule g k o
  metric := by
    obtain ⟨B,hB,h⟩ := P.common_bi
    have hu : 1 ≤ (B:ℝ) := by exact_mod_cast hB
    refine ⟨B,0,fun o => ⟨hu,le_rfl,fun x y => ?_,fun x y => ?_,fun z => ?_⟩⟩
    · rw [add_zero]
      exact (h o).1.dist_le_mul x y
    · rw [sub_zero, inv_mul_le_iff₀ (zero_lt_one.trans_le hu)]
      exact (h o).2.1.le_mul_dist x y
    · obtain ⟨x,rfl⟩ := (h o).2.2 z
      exact ⟨x,(dist_self _).le⟩
  jet o := P.B o 1
  at_zero o a := by
    simpa only [Speed,zero_smul,e.zero,P.based,inv_one,one_mul] using (P.frame o).line a 0
  bounded := by
    obtain ⟨b,hb,h⟩ := P.jets 0
    exact ⟨b,zero_le_one.trans hb,fun o => (h o).value 1⟩

theorem manifold_smooth (o : Ω) : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ ((P.riemannianHull hj).map o) :=
  Riemann.smooth_map e ((smooth_iff _).mp (P.frame o).smooth)

theorem manifold_uniform : UniformFrames e e (P.riemannianHull hj).map :=
  P.hull_uniform hj

theorem manifold_error (g : H) :
    (P.riemannianHull hj).ordinaryError O.p g = Threshold.error O e P.F P.θ g :=
  P.hull_error hj g

theorem manifold_action : (P.riemannianHull hj).shift.koopman = T.S := T.koopman hj

end Family

end QINilpotent.PaperI.Examples.Heis
