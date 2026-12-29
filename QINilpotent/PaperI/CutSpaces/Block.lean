module

public import QINilpotent.PaperI.CutSpaces.Invariants

/-! A central difference with bounded inverse on one orthogonal summand. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology
open scoped RealInnerProductSpace

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Action G E}
open Subgroup

structure Block (M : Space S) (z : G) : Prop where
  central : ∀ g, ∀ x ∈ M.W, S.T g (S.T z x) = S.T z (S.T g x)
  unit : IsUnit (M.T z - 1)

theorem Block.no_fixed {M : Space S} {z : G} (h : Block M z)
    {x : E} (hx : x ∈ M.W) (he : S.T z x = x) : x = 0 := by
  let y : M.W := ⟨x,hx⟩
  have hh : (M.T z - 1) y = (M.T z - 1) 0 := by
    rw [map_zero]
    exact Subtype.ext (show S.T z x - x = 0 from sub_eq_zero.mpr he)
  have he' : y = 0 := by
    obtain ⟨u,hu⟩ := h.unit
    rw [← hu] at hh
    have h' : (u⁻¹.val * u.val) y = (u⁻¹.val * u.val) 0 :=
      congrArg u⁻¹.val hh
    rw [Units.inv_mul] at h'
    exact h'
  exact congrArg Subtype.val he'

variable [CompleteSpace E]

theorem Space.extract (M : Space S) {n : ℕ} {z : G} (hz : z ∈ upperCentralSeries G (n+1))
    (h : M.W ≤ (Space.fixed S (upperCentralSeries G n)).W) {δ : ℝ} (hd : 0 < δ) :
    ∃ B : Space S, B.W ≤ M.W ∧ Block B z ∧
      ∀ x ∈ M.W, x ∈ B.Wᗮ → ⟪x, x - S.T z x⟫ ≤ ‖x‖ ^ 2 * δ := by
  obtain ⟨L,hL,hc,hp,hn⟩ := Root.gap (U := M.T z) (V := M.T z⁻¹)
    (fun x y => S.adj z x y) δ
  let B : Space S := {
    W := L.map M.W.subtype
    closed := M.closed.isClosedMap_subtypeVal _ hL
    stable := by
      rintro g _ ⟨x,hx,rfl⟩
      exact ⟨M.T g x,hc _ (M.restricted hz h g)
        (M.restricted (Subgroup.inv_mem _ hz) h g) x hx,rfl⟩ }
  have le : B.W ≤ M.W := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  refine ⟨B,le,⟨fun g _ hx => Space.central hz g (h (le hx)),?_⟩,?_⟩
  · let := B.complete
    apply Root.isUnit_sub _ hd
    rintro ⟨_,x,hx,rfl⟩
    exact hp x hx
  · intro x hx ho
    apply hn ⟨x,hx⟩
    exact (L.mem_orthogonal _).mpr fun y hy =>
      (B.W.mem_orthogonal _).mp ho _ ⟨y,hy,rfl⟩

end QINilpotent.PaperI.Cuts
