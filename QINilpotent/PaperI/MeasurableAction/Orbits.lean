module

public import QINilpotent.PaperI.MeasurableAction.Product

/-! Joint measurability on the sample space implies strong measurability of every Koopman orbit. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Filter Topology MeasureTheory Metric
open Cuts Mark
open scoped Pointwise ENNReal RealInnerProductSpace

variable {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [Group G] [MeasurableSpace G]

theorem measurable_orbits {S : Action G (Hilbert μ)} (σ : G → Ω → Ω)
    (mp : ∀ g, MeasurePreserving (σ g) μ μ) (joint : Measurable (Function.uncurry σ))
    (act : ∀ g u, ⇑(S.T g u) =ᵐ[μ] u ∘ σ g) (u : Hilbert μ) :
    StronglyMeasurable (fun g => S.T g u) := by
  refine Lp.induction (by simp : (2 : ℝ≥0∞) ≠ ∞)
    (fun x : Hilbert μ => StronglyMeasurable (fun g => S.T g x)) ?_ ?_ ?_ u
  · intro c s hs hμ
    have eq (g : G) : S.T g (indicatorConstLp 2 hs hμ.ne c) = slice μ c (joint hs) g := by
      have e : S.T g (indicatorConstLp 2 hs hμ.ne c) =
          Lp.compMeasurePreserving (σ g) (mp g) (indicatorConstLp 2 hs hμ.ne c) :=
        Lp.ext ((act _ _).trans (Lp.coeFn_compMeasurePreserving _ _).symm)
      rw [e,Lp.indicatorConstLp_compMeasurePreserving]
      rfl
    change StronglyMeasurable (fun g => S.T g (indicatorConstLp 2 hs hμ.ne c))
    simp only [eq]
    exact slice_smeas μ c (joint hs)
  · intro f g hf hg _ h k
    simp only [map_add]
    exact h.add k
  · apply isSeqClosed_iff_isClosed.mp
    intro x y hx hy
    refine stronglyMeasurable_of_tendsto atTop hx (tendsto_pi_nhds.mpr fun g => ?_)
    exact ((S.T g).continuous.tendsto y).comp hy

end QINilpotent.PaperI.Hull
