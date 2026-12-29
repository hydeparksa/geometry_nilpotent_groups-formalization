module

public import QINilpotent.PaperI.ExampleJets.Charts

/-! Uniform smoothness of the frame on arbitrary tilings, and of its first variation before multiplying by the small time. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Contact
open Module Set Filter Topology
open scoped ContDiff
open Heis Paths Metric

namespace Tiling
variable {D : Recipe} (P : Tiling D)

noncomputable def response (g : H) := (P.tile g).response g

theorem at_one (g : H) : ∀ᶠ h in 𝓝 (1 : H), |g.y-(g*h).y| < 1/8 := by
  have hc : Continuous (fun h : H => |g.y-(g*h).y|) := by fun_prop
  exact hc.continuousAt.eventually (gt_mem_nhds (by norm_num))

theorem local_response {g h : H} (hy : |g.y-h.y| < 1/8) :
    P.response h = (P.tile g).response h := by
  by_cases ht : P.tile h = P.tile g
  · rw [response,ht]
  rw [response,((P.tile h).support (P.edge hy ht)).2.2,((P.tile g).support (P.margin hy ht)).2.2]

theorem fit_response : Fits D.domain D.prototype P.response := by
  intro g
  obtain ⟨s,hs,_,eq⟩ := (P.tile g).parameter _ (P.here g)
  refine ⟨s,hs,?_⟩
  filter_upwards [at_one g] with h hh
  exact (P.local_response hh).trans (eq h)

theorem fit_frame : Fits D.domain D.matrix P.frame := by
  intro g
  obtain ⟨s,hs,ht,eq⟩ := (P.tile g).parameter _ (P.here g)
  refine ⟨s,hs,?_⟩
  filter_upwards [at_one g] with h hh
  rw [(P.local_maps hh).2.2,Tile.frame,eq,Recipe.matrix,ht]

theorem field_response : Field P.response := P.fit_response.field D.models

theorem field_frame : Field P.frame := P.fit_frame.field D.matrices

theorem jets_response (D : Recipe) (n : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ P : Tiling D, Jets n B P.response := by
  obtain ⟨B,hB,h⟩ := D.models.jets D.compact n
  exact ⟨B,hB,fun P => h _ P.fit_response⟩

theorem jets_frame (D : Recipe) (n : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ P : Tiling D, Jets n B P.frame := by
  obtain ⟨B,hB,h⟩ := D.matrices.jets D.compact n
  exact ⟨B,hB,fun P => h _ P.fit_frame⟩

end Tiling

end QINilpotent.PaperI.Examples.Contact
