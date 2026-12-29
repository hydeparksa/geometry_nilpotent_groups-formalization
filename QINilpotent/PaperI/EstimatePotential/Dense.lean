module

public import QINilpotent.PaperI.EstimateRapid.Dense
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! Countably many compact kernels suffice to determine a Schwartz distribution. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

namespace Potential

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]

theorem dense [FiniteDimensional ℝ L] {G : Type*} [Group G] [MetricSpace G]
    (e : ExpChart G L) : ∃ S : Set 𝓢(L, ℝ), Dense S ∧ S.Countable := by
  let K := fun n : ℕ => closedBall (0 : L) (n : ℝ)
  choose T ct _ lim using fun n => dense_tests (show IsCompact (K n) from
    isCompact_closedBall _ _) {φ : Kernel e | Supported (K n) φ} (fun _ h => h)
  let S := ⋃ n, asSchwartz '' T n
  refine ⟨S,?_,countable_iUnion fun n => (ct n).image _⟩
  have ds : {f : 𝓢(L, ℝ) | HasCompactSupport (f : L → ℝ)} ⊆ closure S := by
    intro f hf
    let φ : Kernel e := ofChart f f.smooth' hf (by simp)
    have ef : asSchwartz φ = f := by
      ext x
      exact value_ofChart (e := e) (Ω := univ) f.smooth' hf (by simp) x
    have sf : HasCompactSupport (value φ) := value_compact φ
    obtain ⟨R,hR⟩ := sf.isCompact.isBounded.subset_closedBall (0 : L)
    obtain ⟨n,hn⟩ := exists_nat_ge R
    obtain ⟨s,hs,ls⟩ := lim n φ (hR.trans (closedBall_subset_closedBall hn))
    rw [ef] at ls
    exact mem_closure_of_tendsto ls (Eventually.of_forall fun j =>
      mem_iUnion.mpr ⟨n,mem_image_of_mem _ (hs j)⟩)
  intro x
  exact closure_minimal ds isClosed_closure (SchwartzMap.dense_hasCompactSupport x)

end Potential

end QINilpotent.PaperI.Estimates
