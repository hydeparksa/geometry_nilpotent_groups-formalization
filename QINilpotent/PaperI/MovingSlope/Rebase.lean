module

public import QINilpotent.PaperI.MovingCone.Controls
public import QINilpotent.PaperI.MovingSlope.Uniform

/-! The limiting slope along a letter is independent of every fixed change of origin. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)

attribute [local instance] gradedMetric graded_left
  Submodule.isClosed_of_finiteDimensional homogeneousQuotient isometric_quotient

variable {P Q} (Φ : Identification P Q)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Cocycle μ G d}

variable (p : Dual ℝ (letters Q)) (X : letters Q)

noncomputable def sample (f : G → H) (r : ℝ) :=
  p (projection Q (d.exp.symm (f (e.exp (r • letter Φ X)))))

theorem ray_sample (ω : Ω) (r : ℝ) :
    ray Φ F p X ω r = sample Φ p X (originalMap F ω) r := by
  rw [ray,sample,originalMap,d.exp.symm_apply_apply]

theorem sample_sub (f h : G → H) (r : ℝ) :
    sample Φ p X f r / r - sample Φ p X h r / r =
      p (projection Q (logAt Q r ((h (e.exp (r • letter Φ X)))⁻¹ *
        f (e.exp (r • letter Φ X))))) := by
  rw [sample,sample,logAt,projection_dil,projection_sub,map_smul p,map_sub p,smul_eq_mul]
  ring

theorem sample_rebase {f : G → H} {A : ℝ}
    (upper : ∀ x y, Controls P Q A (x⁻¹*y) ((f x)⁻¹ * f y)) (b : G) :
    Tendsto (fun r => sample Φ p X (rebased f b) r / r - sample Φ p X f r / r)
      atTop (𝓝 0) := by
  let h (z : G) := f (b*z)
  let a := p (projection Q (d.exp.symm (f b)))
  have ht := logAt_conjugate P tendsto_id (letter Φ X) b
  have hc := logAt_controls P tendsto_id Q
    (fun r => upper (e.exp (r • letter Φ X)) (b * e.exp (r • letter Φ X))) ht
  have hl := ((p.comp (projection Q)).continuous_of_finiteDimensional.tendsto _).comp hc
  rw [map_zero] at hl
  have h₀ : Tendsto (fun r : ℝ => a/r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hd := hl.sub h₀
  rw [sub_zero] at hd
  refine hd.congr' (.of_forall fun r => ?_)
  change p (projection Q (logAt Q r ((f (e.exp (r • letter Φ X)))⁻¹ *
    h (e.exp (r • letter Φ X))))) - a/r = _
  rw [← sample_sub]
  unfold sample
  simp only [Geometry.rebased,projection_sub,map_sub p]
  unfold h a
  ring

theorem same_slope {f : G → H} {A : ℝ}
    (upper : ∀ x y, Controls P Q A (x⁻¹*y) ((f x)⁻¹ * f y)) (b : G) {a z : ℝ}
    (h : Tendsto (fun r => sample Φ p X f r / r) atTop (𝓝 a))
    (k : Tendsto (fun r => sample Φ p X (rebased f b) r / r) atTop (𝓝 z)) : z = a :=
  sub_eq_zero.mp (tendsto_nhds_unique (k.sub h) (sample_rebase Φ p X upper b))

end QINilpotent.PaperI.Moving
