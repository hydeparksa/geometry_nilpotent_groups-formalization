module

public import QINilpotent.PaperI.ThresholdPair.Series

/-! Paper I §20, le:pairing. The projected scores have a common summable majorant, so the common limit is computed on the uncut flow. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
open Cuts Mark
open scoped RealInnerProductSpace
universe u

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {Y : L} {v u : E} (hS : S.Strong)
variable {w z : ℝ → ℝ} {a b r : ℝ} {M : Space S}
variable (hw : Envelope w) (hz : Envelope z) (hu : Growth e S Y u w a)
    (hv : Growth e S Y v z b)
variable (sum : Summable (dyad w z))

include hS hw hz hu hv sum

theorem original :
    Tendsto (score e S Y u v) atTop (𝓝 (limit e S Y u v)) := by
  have t := score_limit hS hw hz hu hv sum (Space.whole S)
  rwa [(Space.whole S).eq (show v ∈ (Space.whole S).W from Submodule.mem_top)] at t

theorem le_pairing [IsTopologicalGroup G] {P : ℕ → Space S}
    (cut : Common e P) (cen : v ∈ (Space.fixed S ⊤).Wᗮ)
    {p : ℕ → E} (d : ∀ j, S.HasD e Y (p j) ((P j).P u)) :
    Tendsto (fun j => ⟪p j,v⟫) atTop (𝓝 (limit e S Y u v)) := by
  have pv : Tendsto (fun j => (P j).P v) atTop (𝓝 v) := by
    simpa only [(Space.fixed S ⊤).kill cen,sub_zero] using cut.strong v
  have convergence (n : ℕ) :
      Tendsto (fun j => score e S Y u ((P j).P v) n) atTop (𝓝 (score e S Y u v n)) :=
    tendsto_const_nhds.inner pv
  have terms (n : ℕ) :
      Tendsto (fun j => change e S Y u ((P j).P v) n) atTop (𝓝 (change e S Y u v n)) :=
    (convergence (n+1)).sub (convergence n)
  have series := tendsto_tsum_of_dominated_convergence (sum.mul_left (5*a*b)) terms
    (Eventually.of_forall fun j => leap hS hw hz hu hv (P j))
  have eq (j : ℕ) := fixed_cut hS hw hz hu hv sum (d j)
  simp_rw [← eq]
  exact (convergence 0).add series

end Threshold

end QINilpotent.PaperI
