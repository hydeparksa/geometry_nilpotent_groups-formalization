module

public import QINilpotent.PaperI.CurveLift.Uniqueness

/-! Uniformly Lipschitz lifts converge pointwise with their first projections. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    {f g : ℝ → G}

include H

theorem lifts_tendsto {I : Type*} {l : Filter I} {u : I → ℝ → G}
    (ho : ∀ᶠ j in l, u j 0 = 1) (hu : ∀ᶠ j in l, LipschitzWith K (u j))
    (hf : LipschitzWith J f) (h₀ : f 0 = 1)
    (hp : ∀ t, Tendsto (fun j => H.horizontal.p (u j t)) l (𝓝 (H.horizontal.p (f t))))
    (t : ℝ) : Tendsto (fun j => u j t) l (𝓝 (f t)) := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  refine (Filter.tendsto_iff_ultrafilter _ _ _).mpr fun U hU => ?_
  have bnd (s t : ℝ) : ∀ᶠ j in (U : Filter I), dist (u j s) (u j t) ≤ K * dist s t :=
    (hu.mono fun _ h => h.dist_le_mul s t).filter_mono hU
  obtain ⟨g,one,lip,lim⟩ := compact_curves D (ho.filter_mono hU) bnd
  have eq := lifts_eq H lip hf (one.trans h₀.symm) fun s =>
    tendsto_nhds_unique (H.horizontal.cont.continuousAt.tendsto.comp (lim s))
      ((hp s).mono_left hU)
  rw [← eq]
  exact lim t

end QINilpotent.PaperI.Geometry
