module

public import QINilpotent.PaperI.VelocityMC.Theorem

/-! The spatial action on fourth moments and its multiplication rule. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] {S : Action G (Hilbert μ)}
namespace Spatial
variable (T : Spatial S)
variable [IsProbabilityMeasure μ]

noncomputable def pull (g : G) : Fourth μ →L[ℝ] Fourth μ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (T.shift g) (T.mp g)).toContinuousLinearMap

omit [IsProbabilityMeasure μ] in
theorem pull_ae (g : G) (x : Fourth μ) :
    ⇑(T.pull g x) =ᵐ[μ] x ∘ T.shift g := Lp.coeFn_compMeasurePreserving x (T.mp g)

omit [IsProbabilityMeasure μ] in
theorem dist_pull (g : G) (x y : Fourth μ) : dist (T.pull g x) (T.pull g y) = dist x y :=
  (Lp.isometry_compMeasurePreserving (p := 4) (E := ℝ) (T.mp g)).dist_eq x y

theorem pull_embed (g : G) (x : Fourth μ) : S.T g (embed x) = embed (T.pull g x) := by
  apply Lp.ext
  exact ((T.apply g _).trans ((T.mp g).quasiMeasurePreserving.ae_eq_comp (embed_ae x))).trans
    ((embed_ae _).trans (T.pull_ae _ _)).symm

omit [IsProbabilityMeasure μ] in
theorem pull_times (g : G) (x y : Fourth μ) :
    S.T g (times x y) = times (T.pull g x) (T.pull g y) := by
  apply Lp.ext
  apply ((T.apply g _).trans ((T.mp g).quasiMeasurePreserving.ae_eq_comp (times_ae x y))).trans
  exact ((times_ae _ _).trans ((T.pull_ae g x).mul (T.pull_ae g y))).symm

noncomputable def pullHom : G →* (Fourth μ →L[ℝ] Fourth μ) where
  toFun := T.pull
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    apply embed_injective
    rw [← T.pull_embed,S.one]
    rfl
  map_mul' g k := by
    apply ContinuousLinearMap.ext
    intro x
    apply embed_injective
    change embed (T.pull (g*k) x) = embed (T.pull g (T.pull k x))
    rw [← T.pull_embed,← T.pull_embed,← T.pull_embed,S.mul]

end Spatial

end QINilpotent.PaperI.Scaling
