module

public import QINilpotent.PaperI.HessianSlow.Split

/-! Bounds after transferring a derivative in the cubic expression. The quotient gain occurs on an undifferentiated factor. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {Ω G L U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X Y : L} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {S : Action G (Hilbert μ)} {R : Potential S T} {A B : Coefficients Ω U}
variable {σ : DyadicLaw G} {D E : Submodule ℝ U} {ε : ℝ} {y : U}
variable [FiniteDimensional ℝ U]

structure Slow (R : Potential S T) (σ : DyadicLaw G) (D E : Submodule ℝ U)
    (ε : ℝ) : Prop where
  pos : 0 < ε
  small : ε < 1/10
  last : Vanishes T ⊤ D D
  common : E ≤ T.common
  raw : Boxes μ σ 1 R.f
  off : Boxes μ σ (1-5*ε) (fun x ω => outside D (R.f x ω))
  second : Boxes μ σ (1-ε) (fun x ω => outside E (R.f x ω))

namespace Slow

variable (s : Slow R σ D E ε) (h : Equations R e X A)

include s h

theorem error_cost :
    Boxes μ σ (2-5*ε) (fun x ω => R.error A x ω -
      (T.T (A.v (R.P.shift x ω)) (R.f x ω) (outside D (R.f x ω)) +
        T.T (R.f x ω) (A.v (R.P.shift x ω)) (outside D (R.f x ω)) +
        T.T (R.f x ω) (R.f x ω) (outside D (A.v (R.P.shift x ω)))) / 3) := by
  have v := h.speed_cost (σ := σ)
  have f := (h.affine_cost s.raw (by norm_num)).raise (b := 2-5*ε) (by linarith [s.small])
  have p := s.raw.triple s.off (v.sub (v.map (outside D))) T
  have q := v.triple s.raw s.off T
  have r := s.raw.triple v s.off T
  rw [show (1:ℝ)+(1-5*ε)+0 = 2-5*ε by ring] at p
  rw [show (0:ℝ)+1+(1-5*ε) = 2-5*ε by ring] at q
  rw [show (1:ℝ)+0+(1-5*ε) = 2-5*ε by ring] at r
  exact (f.add (((p.sub q).sub r).div 3)).congr fun _ =>
    Eventually.of_forall fun _ => (split_error s.last _ _ _).symm

end Slow

end QINilpotent.PaperI.Powers
