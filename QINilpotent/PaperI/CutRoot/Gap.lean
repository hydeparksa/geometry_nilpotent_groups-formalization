module

public import QINilpotent.PaperI.CutRoot.Split

/-! Splitting off a closed subspace where a single group difference is coercive. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
namespace Root
variable {A : E →L[ℝ] E}

theorem gap {U V : E →L[ℝ] E} (h : ∀ x y, ⟪x, U y⟫ = ⟪V x, y⟫) (δ : ℝ) :
    ∃ M : Submodule ℝ E, IsClosed (M : Set E) ∧
      (∀ B, Commute B U → Commute B V → ∀ x ∈ M, B x ∈ M) ∧
      (∀ x ∈ M, ‖x‖ ^ 2 * δ ≤ ⟪x,x - U x⟫) ∧
        ∀ x ∈ Mᗮ, ⟪x,x - U x⟫ ≤ ‖x‖ ^ 2 * δ := by
  let a := 2 * (1 - δ)
  let A : E →L[ℝ] E := a • (1 : E →L[ℝ] E) - (U + V)
  have he (x : E) : A x = a • x - (U x + V x) := rfl
  have hr (x y : E) : ⟪x, V y⟫ = ⟪U x, y⟫ := by
    rw [real_inner_comm, ← h, real_inner_comm]
  have hs : IsSelfAdjoint A := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro x y
    change ⟪A x,y⟫ = ⟪x,A y⟫
    rw [he, he, inner_sub_left, inner_add_left, inner_sub_right, inner_add_right, h, hr,
      real_inner_smul_left, real_inner_smul_right, add_comm ⟪U x,y⟫]
  have hd (x : E) : ⟪x,A x⟫ = 2 * (⟪x,x - U x⟫ - ‖x‖ ^ 2 * δ) := by
    rw [he, inner_sub_right, inner_add_right, real_inner_smul_right, inner_sub_right,
      real_inner_self_eq_norm_sq, hr, real_inner_comm x (U x)]
    unfold a
    ring
  obtain ⟨M,hm,hc,hp,hn⟩ := Root.split hs
  refine ⟨M,hm,fun B hu hv => hc B (((Commute.one_right B).smul_right a).sub_right
    (hu.add_right hv)),?_,?_⟩
  · intro x hx
    linarith [hp x hx, hd x]
  · intro x hx
    linarith [hn x hx, hd x]

theorem isUnit_sub (U : E →L[ℝ] E) {δ : ℝ} (hd : 0 < δ)
    (h : ∀ x, ‖x‖ ^ 2 * δ ≤ ⟪x,x - U x⟫) : IsUnit (U - 1) := by
  apply ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map (c := ⟨δ,hd.le⟩) _
    (show (0:ℝ) < δ from hd)
  intro x
  change ‖x‖ ^ 2 * δ ≤ ‖⟪U x - x, x⟫‖
  rw [real_inner_comm, ← neg_sub, inner_neg_right, norm_neg, Real.norm_eq_abs]
  exact (h x).trans (le_abs_self _)

end Root

end QINilpotent.PaperI.Cuts
