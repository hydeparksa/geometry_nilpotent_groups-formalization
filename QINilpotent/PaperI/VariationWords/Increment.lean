module

public import QINilpotent.PaperI.VariationWords.Trace

/-! On each line the displacement is transported by the model before adding the error of the new segment. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {U : Substitution H} {l : Ultrafilter ℕ} {B : V →ₗ[ℝ] V} {u : G → V}
namespace Motion
variable (m : Motion U l B u) [IsIsometricSMul G G]

noncomputable def piece (n : ℕ) (w : List V) (v : V) :=
  segment H.horizontal (m.A n v) (m.curve n w v)

noncomputable def piece₂ (n : ℕ) (w : List V) (v : V) (s t : ℝ) :=
  second H.truncation (m.ε n) (m.piece n w v s t)

noncomputable def piece₃ (n : ℕ) (w : List V) (v : V) (s t : ℝ) :=
  third H.truncation (m.ε n) (m.piece n w v s t)

omit [IsIsometricSMul G G] [FiniteDimensional ℝ V] in
theorem relative_step (n : ℕ) (w : List V) (v : V) (s t : ℝ) :
    m.relative n ((t • v) :: w) =
      transport H.horizontal ((t-s) • m.A n v) (m.relative n ((s • v) :: w)) *
        m.piece n w v s t := by
  have eq : m.model n (wordPoint H ((t • v) :: w)) =
      m.model n (wordPoint H ((s • v) :: w)) * step H.horizontal (m.A n v) s t := by
    simp only [model,wordPoint,map_mul,U.lift,map_smul,mul_assoc]
    simpa only [step,sub_zero] using
      congrArg (U.act (m.A n) (wordPoint H w) * ·) (step_mul H.horizontal (m.A n v) 0 s t).symm
  unfold relative
  rw [eq]
  exact relative_update H.horizontal (m.A n v) (m.curve n w v) s t _

theorem middle_step (n : ℕ) (w : List V) (v : V) (s t : ℝ) :
    m.middle n ((t • v) :: w) = m.middle n ((s • v) :: w) + m.piece₂ n w v s t +
      defect₂ H.tensor (m.ε n) ((t-s) • m.A n v)
        (m.first n w v s) (m.first n w v t - m.first n w v s) := by
  unfold middle
  rw [m.relative_step n w v s t]
  exact update₂ _ (m.pos n) (m.first_relative n _) ((m.trace n w v).first_seg s t) _

theorem top_step (n : ℕ) (w : List V) (v : V) (s t : ℝ) :
    m.top n ((t • v) :: w) = m.top n ((s • v) :: w) + m.piece₃ n w v s t +
      defect₃ H.tensor (m.ε n) ((t-s) • m.A n v)
        (m.first n w v s) (m.first n w v t - m.first n w v s)
        (m.middle n ((s • v) :: w)) (m.piece₂ n w v s t) := by
  unfold top
  rw [m.relative_step n w v s t]
  exact update₃ _ (m.pos n) (m.first_relative n _) ((m.trace n w v).first_seg s t) _

end Motion

end QINilpotent.PaperI.Geometry.Variation
