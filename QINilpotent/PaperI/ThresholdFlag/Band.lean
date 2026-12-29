module

public import QINilpotent.PaperI.ThresholdFlag.Average
public import QINilpotent.PaperI.ThresholdFlag.Split
public import QINilpotent.PaperI.ThresholdFlag.Sinc

/-! On a flag summand the flow commutes with the action. Its angular cut is the nonnegative spectral space of sin(1) minus the symmetric average. -/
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
namespace Frequency
variable {x y : E} {r t : ℝ} {M : Space S}
open Real

structure Band (hS : S.Strong) (e : ExpChart G L) (M : Space S) (Y : L) (r : ℝ) where
  piece : Space S
  sub : piece.W ≤ M.W
  above : ∀ x ∈ piece.W, ⟪x,mean hS e Y r x⟫ ≤ sin 1 * ‖x‖^2
  below : ∀ x ∈ M.W, x ∈ piece.Wᗮ → sin 1 * ‖x‖^2 ≤ ⟪x,mean hS e Y r x⟫
  edge : ∀ x ∈ M.W, mean hS e Y r x = sin 1 • x → x ∈ piece.W
  stable : ∀ T : E →L[ℝ] E, Commute T (mean hS e Y r) →
    Set.MapsTo T M.W M.W → Set.MapsTo T piece.W piece.W

variable (central : ∀ g (t : ℝ) x, x ∈ M.W →
      S.T g (S.T (e.exp (t • Y)) x) = S.T (e.exp (t • Y)) (S.T g x))

include central

theorem comm_on (g : G) :
    Commute (S.T g * M.P) (mean hS e Y r) := by
  have eq (s : ℝ) (x : E) : S.T g (inc e S Y (M.P x) s) =
      inc e S Y (S.T g (M.P x)) s := by
    unfold inc
    rw [← (S.T g).intervalIntegral_comp_comm
      ((line_cont hS e Y (M.P x)).intervalIntegrable _ _)]
    simp_rw [fun t => central g t _ (M.mem x)]
  apply ContinuousLinearMap.ext
  intro x
  change S.T g (M.P (mean hS e Y r x)) = mean hS e Y r (S.T g (M.P x))
  rw [← mean_comm,mean_apply,mean_apply,map_smul,map_sub,eq,eq]

theorem band_exists (r : ℝ) : Nonempty (Band hS e M Y r) := by
  let A := sin 1 • (1 : E →L[ℝ] E) - mean hS e Y r
  have self : IsSelfAdjoint A := by
    refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr ?_
    intro x y
    change ⟪sin 1 • x - mean hS e Y r x,y⟫ = ⟪x,sin 1 • y - mean hS e Y r y⟫
    rw [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,symmetric hS]
  have eval (x : E) : ⟪x,A x⟫ = sin 1 * ‖x‖^2 - ⟪x,mean hS e Y r x⟫ := by
    change ⟪x,sin 1 • x - mean hS e Y r x⟫ = _
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  obtain ⟨N,hN,stable,kernel,hp,hn⟩ := split_closed self
  let B : Space S := {
    W := M.W ⊓ N
    closed := M.closed.inter hN
    stable := by
      intro g x hx
      refine ⟨M.stable _ _ hx.1,?_⟩
      have com : Commute (S.T g * M.P) A :=
        ((Commute.one_right _).smul_right _).sub_right (comm_on hS central g)
      have k : S.T g (M.P x) ∈ N := stable _ com _ hx.2
      rwa [M.eq hx.1] at k }
  refine ⟨B,inf_le_left,?_,?_,?_,?_⟩
  · intro x hx
    exact sub_nonneg.mp ((eval x) ▸ (hp x hx.2))
  · intro x hx ho
    have com : Commute M.P A := by
      refine ((Commute.one_right M.P).smul_right (sin 1)).sub_right ?_
      exact ContinuousLinearMap.ext (fun x => (mean_comm hS M).symm)
    have orth : x ∈ Nᗮ := by
      refine (Submodule.mem_orthogonal _ _).mpr ?_
      intro y hy
      have he := (Submodule.mem_orthogonal _ _).mp ho (M.P y)
        ⟨M.mem y,stable _ com _ hy⟩
      rwa [M.symm,M.eq hx] at he
    exact sub_nonpos.mp ((eval x) ▸ hn x orth)
  · intro x hx he
    exact ⟨hx,kernel _ (sub_eq_zero.mpr he.symm)⟩
  intro T comm map x hx
  have com : Commute T A := ((Commute.one_right T).smul_right (sin 1)).sub_right comm
  exact ⟨map hx.1,stable T com x hx.2⟩

end Frequency

end Threshold

end QINilpotent.PaperI
