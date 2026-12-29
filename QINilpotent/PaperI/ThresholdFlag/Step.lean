module

public import QINilpotent.PaperI.ThresholdFlag.Basic

/-! One step of the central flag, splitting off the vectors moved by a prescribed flow. -/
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
namespace Step
variable {M : Space S} {x : E}

def Central (e : ExpChart G L) (S : Action G E) (M : Space S) (Y : L) :=
  ∀ g (t : ℝ) x, x ∈ M.W → S.T g (S.T (e.exp (t • Y)) x) = S.T (e.exp (t • Y)) (S.T g x)

def Fixed (e : ExpChart G L) (S : Action G E) (Y : L) (x : E) :=
  ∀ t : ℝ, S.T (e.exp (t • Y)) x = x

variable (h : Central e S M Y)

def nextSpace : Space S where
  W := {
    carrier := {x | x ∈ M.W ∧ Fixed e S Y x}
    zero_mem' := ⟨M.W.zero_mem,fun t => map_zero _⟩
    add_mem' := fun {x y} hx hy => ⟨M.W.add_mem hx.1 hy.1,fun t => by
      rw [map_add,hx.2 t,hy.2 t]⟩
    smul_mem' := fun r x hx => ⟨M.W.smul_mem r hx.1,fun t => by rw [map_smul,hx.2 t]⟩ }
  closed := by
    refine M.closed.inter (show IsClosed {x | Fixed e S Y x} from ?_)
    simp only [Fixed,ofPred_forall]
    exact isClosed_iInter fun t => isClosed_eq (S.T _).continuous continuous_id
  stable := fun g x hx => ⟨M.stable g _ hx.1,fun t => by rw [← h g t x hx.1,hx.2 t]⟩

noncomputable def piece := M.meet (nextSpace h).perp

omit [CompleteSpace E] in section

theorem mem : x ∈ (nextSpace h).W ↔ x ∈ M.W ∧ Fixed e S Y x := Iff.rfl

theorem sub : (nextSpace h).W ≤ M.W := fun _ hx => hx.1

theorem piece_sub : (piece h).W ≤ M.W := inf_le_left

theorem piece_orth : (piece h).W ≤ (nextSpace h).Wᗮ := inf_le_right

end

theorem piece_proj (x : E) : (piece h).P x = M.P x - (nextSpace h).P x :=
  M.proj_drop _ (sub h) x

theorem piece_free (x : E) (hx : x ∈ (piece h).W) (hf : Fixed e S Y x) : x = 0 := by
  have he : x ∈ (nextSpace h).W := ⟨hx.1,hf⟩
  exact ((nextSpace h).eq he).symm.trans ((nextSpace h).kill hx.2)

omit [CompleteSpace E] [TopologicalSpace G] in
theorem flip {N : Space S} (le : M.W ≤ N.Wᗮ) : N.W ≤ M.Wᗮ :=
  N.W.le_orthogonal_orthogonal.trans (Submodule.orthogonal_le le)

end Step

end Threshold

end QINilpotent.PaperI
