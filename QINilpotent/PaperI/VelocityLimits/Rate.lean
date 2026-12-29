module

public import QINilpotent.PaperI.VelocityLimits.Products

/-! Logarithmic derivatives at zero in all finite moments. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → Ω → E} {h : ℝ → Ω → F} {a b v w : Ω → E} {d u : Ω → F}

structure Rate (μ : Measure Ω) (f : ℝ → Ω → E) (a v : Ω → E) : Prop where
  start : f 0 =ᵐ[μ] a
  base : HasMoments μ a
  quot : Approaches μ (𝓝[≠] (0 : ℝ)) (fun t ω => t⁻¹ • (f t ω - a ω)) v

namespace Rate

theorem velocity (h : Rate μ f a v) : HasMoments μ v := h.quot.target

theorem congr (s : Rate μ f a v) (eq : ∀ t, f t =ᵐ[μ] g t)
    (e : a =ᵐ[μ] b) (e' : v =ᵐ[μ] w) : Rate μ g b w := by
  refine ⟨(eq 0).symm.trans (s.start.trans e),s.base.congr e,s.quot.congr ?_ e'⟩
  apply Eventually.of_forall
  intro t
  filter_upwards [eq t,e] with ω x y
  rw [x,y]

variable [IsProbabilityMeasure μ]

theorem fixed (s : HasMoments μ a) : Rate μ (fun _ => a) a (fun _ => 0) := by
  refine ⟨ae_eq_refl _,s,?_⟩
  simp only [sub_self,smul_zero]
  exact .fixed (.const _)

theorem shift (s : Rate μ f a v) {σ : Ω → Ω} (hσ : MeasurePreserving σ μ μ) :
    Rate μ (fun t ω => f t (σ ω)) (fun ω => a (σ ω)) (fun ω => v (σ ω)) :=
  ⟨hσ.quasiMeasurePreserving.ae_eq_comp s.start,s.base.shift hσ,s.quot.shift hσ⟩

theorem pair (s : Rate μ f a v) (t : Rate μ h d u) :
    Rate μ (fun i ω => (f i ω,h i ω)) (fun ω => (a ω,d ω)) (fun ω => (v ω,u ω)) := by
  refine ⟨?_,s.base.pair t.base,s.quot.pair t.quot⟩
  filter_upwards [s.start,t.start] with ω x y
  rw [x,y]

theorem linear [FiniteDimensional ℝ E] (s : Rate μ f a v) (A : E →ₗ[ℝ] F) :
    Rate μ (fun i ω => A (f i ω)) (fun ω => A (a ω)) (fun ω => A (v ω)) := by
  refine ⟨s.start.mono fun _ eq => congrArg A eq,s.base.linear A,?_⟩
  simpa only [map_smul,map_sub] using s.quot.linear A

end Rate

end QINilpotent.PaperI.Scaling
