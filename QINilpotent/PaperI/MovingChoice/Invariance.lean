module

public import QINilpotent.PaperI.MovingChoice.Extreme

/-! An extreme point for continuous tests is an ergodic law. General mixtures can be recentered into midpoints. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric

open Hull.Decomposition
universe u
variable {G : Type*} {Ω : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [SecondCountableTopology Ω]
    (T : Motion G Ω)

namespace Motion

noncomputable def observable (f : C(Ω,ℝ)) : C(↥(T.laws ⊤),ℝ) :=
  ⟨fun y => ∫ ω, f ω ∂(y.val : Measure Ω),
    (ProbabilityMeasure.continuous_integral_of_compactSpace f).comp continuous_subtypeVal⟩

theorem observables_separate (x y : ↥(T.laws ⊤))
    (h : ∀ f, T.observable f x = T.observable f y) : x = y := by
  apply Subtype.ext
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_integral_eq_on_compactlySupported
  exact fun f => h f.toContinuousMap

theorem ergodic_extreme {x : ↥(T.laws ⊤)} (h : Extreme T.observable x) :
    T.Ergodic x.val := by
  apply T.extreme_ergodic x.property
  intro u v m
  obtain ⟨a,b,ha,hb,ab,he⟩ := m.blend
  let t := min a b
  have ht : 0 < t := lt_min ha hb
  have ha₁ : 0 ≤ a+t := by positivity
  have ha₂ : 0 ≤ a-t := sub_nonneg.mpr (min_le_left _ _)
  have hb₁ : 0 ≤ b-t := sub_nonneg.mpr (min_le_right _ _)
  have hb₂ : 0 ≤ b+t := by positivity
  have hs : a+t+(b-t)=1 := by linarith
  have hr : a-t+(b+t)=1 := by linarith
  let y : ↥(T.laws ⊤) := ⟨_, Blend.invariant T ha₁ hb₁ hs m.left m.right⟩
  let z : ↥(T.laws ⊤) := ⟨_, Blend.invariant T ha₂ hb₂ hr m.left m.right⟩
  have hy (f : C(Ω,ℝ)) : T.observable f y =
      (a+t) * (∫ ω, f ω ∂(u : Measure Ω)) + (b-t) * ∫ ω, f ω ∂(v : Measure Ω) :=
    Blend.integral ha₁ hb₁ hs u v f
  have hz (f : C(Ω,ℝ)) : T.observable f z =
      (a-t) * (∫ ω, f ω ∂(u : Measure Ω)) + (b+t) * ∫ ω, f ω ∂(v : Measure Ω) :=
    Blend.integral ha₂ hb₂ hr u v f
  have eq := h y z (fun f => by
    rw [hy,hz]
    exact (he f).trans (by ring))
  have same (f : C(Ω,ℝ)) :
      (∫ ω, f ω ∂(u : Measure Ω)) = ∫ ω, f ω ∂(v : Measure Ω) := by
    have e := (hy f).symm.trans ((congrArg (T.observable f) eq).trans (hz f))
    apply mul_left_cancel₀ ht.ne'
    linarith
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  refine (he f.toContinuousMap).trans ?_
  rw [← same,← add_mul,ab,one_mul]
  rfl

end Motion

end QINilpotent.PaperI.Hull
