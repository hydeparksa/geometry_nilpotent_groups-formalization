module

public import QINilpotent.PaperI.VelocityLimits.Fields

/-! Linear operations with non-constant limits. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω E F I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f g : I → Ω → E} {h : I → Ω → F}
    {l : Filter I} {m : Filter J} {a b : Ω → E} {d : Ω → F} {p : ℝ≥0∞}
variable [IsProbabilityMeasure μ]
namespace Approaches

theorem fixed {a : Ω → E} (s : HasMoments μ a) : Approaches μ l (fun _ => a) a := by
  refine ⟨s,?_⟩
  simp only [sub_self]
  exact .const _

theorem deterministic {v : I → E} {x : E} (s : Tendsto v l (𝓝 x)) :
    Approaches μ l (fun i _ => v i) (fun _ => x) :=
  ⟨.const _,.deterministic (by simpa only [sub_self] using s.sub (tendsto_const_nhds (x := x)))⟩

theorem shift (s : Approaches μ l f a) {σ : Ω → Ω} (hσ : MeasurePreserving σ μ μ) :
    Approaches μ l (fun i ω => f i (σ ω)) (fun ω => a (σ ω)) :=
  ⟨s.target.shift hσ, s.error.shift (σ := fun _ => σ) (fun _ => hσ)⟩

theorem add (s : Approaches μ l f a) (t : Approaches μ l g b) :
    Approaches μ l (fun i ω => f i ω + g i ω) (fun ω => a ω + b ω) := by
  refine ⟨s.target.add t.target,?_⟩
  simp only [add_sub_add_comm]
  simpa only [add_zero] using s.error.add t.error

theorem sub (s : Approaches μ l f a) (t : Approaches μ l g b) :
    Approaches μ l (fun i ω => f i ω - g i ω) (fun ω => a ω - b ω) := by
  refine ⟨s.target.sub t.target,?_⟩
  simp only [sub_sub_sub_comm (f _ _) (g _ _) (a _) (b _)]
  simpa only [sub_zero] using s.error.sub t.error

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem clm (s : Approaches μ l f a) (A : E →L[ℝ] F) :
    Approaches μ l (fun i ω => A (f i ω)) (fun ω => A (a ω)) :=
  ⟨s.target.clm A,by simpa only [map_zero,map_sub] using s.error.clm A⟩

theorem linear [FiniteDimensional ℝ E] (s : Approaches μ l f a) (A : E →ₗ[ℝ] F) :
    Approaches μ l (fun i ω => A (f i ω)) (fun ω => A (a ω)) := s.clm A.toContinuousLinearMap

theorem pair (s : Approaches μ l f a) (t : Approaches μ l h d) :
    Approaches μ l (fun i ω => (f i ω,h i ω)) (fun ω => (a ω,d ω)) :=
  ⟨s.target.pair t.target,s.error.pair t.error⟩

end Approaches

end QINilpotent.PaperI.Scaling
