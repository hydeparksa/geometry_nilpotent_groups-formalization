module

public import QINilpotent.PaperI.CurveLift.Compact

/-! Lifting a Lipschitz first coordinate through the identity. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

variable {G : Type*} [Group G] [MetricSpace G] {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} (P : Horizontal e D V)
variable [IsIsometricSMul G G] {C : ℝ≥0}
    (hC : ∀ v, dist 1 (P.lift v) ≤ C * ‖v‖) {u : ℝ → V} (hu : LipschitzWith K u)

include hC hu

theorem based_lift [FiniteDimensional ℝ L] (hu₀ : u 0 = 0) :
    ∃ g : ℝ → G, g 0 = 1 ∧ LipschitzWith (C*K) g ∧ ∀ t, P.p (g t) = u t := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  let l := Ultrafilter.of (atTop : Filter (Finset ℝ))
  have mem (t : ℝ) : ∀ᶠ S in (l : Filter (Finset ℝ)), t ∈ S := by
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    filter_upwards [eventually_ge_atTop ({t} : Finset ℝ)] with S hS
    exact hS (Finset.mem_singleton_self t)
  choose f hf hL using sample_lift P hC hu
  let F (S : Finset ℝ) (t : ℝ) := (f S 0)⁻¹ * f S t
  have bnd (s t : ℝ) : ∀ᶠ S in (l : Filter (Finset ℝ)),
      dist (F S s) (F S t) ≤ ↑(C*K) * dist s t := by
    filter_upwards [mem s,mem t] with S hs ht
    simpa only [F,dist_mul_left] using hL S s hs t ht
  obtain ⟨g,one,lip,lim⟩ := compact_curves D (.of_forall fun S => inv_mul_cancel _) bnd
  refine ⟨g,one,lip,fun t => tendsto_nhds_unique_of_eventuallyEq
    (P.cont.continuousAt.tendsto.comp (lim t)) tendsto_const_nhds ?_⟩
  filter_upwards [mem 0,mem t] with S h0 ht
  change P.p (F S t) = u t
  simp only [F,P.add,P.inv,hf S 0 h0,hf S t ht,hu₀,neg_zero,zero_add]

end QINilpotent.PaperI.Geometry
