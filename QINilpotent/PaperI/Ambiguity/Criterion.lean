module

public import QINilpotent.PaperI.Ambiguity.Shear

/-! A separating family of normal coordinates suffices to show vanishing on the second term. -/
@[expose] public section
namespace QINilpotent.PaperI.Ambiguity
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak Mark Scaling
open scoped RealInnerProductSpace ENNReal Pointwise

variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (B B' : L ≃ₗ⁅ℝ⁆ H)
variable {U : Type*} [AddCommGroup U] [Module ℝ U] (V : Piece N (second N) U)
    (hc : Central N) (mem : ∀ x, delta B B' x ∈ second N)
    (test : ∀ z ∈ third N, z ≠ 0 → ∃ (f : Dual ℝ H) (n : ℕ) (D : Diagonal V f n),
      f z ≠ 0 ∧ ∀ (i : Fin n) (y : H), y ∈ N → D.x i (V.p y) = 0 →
        D.row i (delta B B' y) = 0)
include hc mem test

theorem kills_second (z : H) (hz : z ∈ second N) : delta B B' z = 0 := by
  refine kill_bracket (delta B B') N N ?_ z hz
  intro x hx y hy
  by_contra hne
  obtain ⟨f,n,D,ne,ker⟩ := test _ (on_bracket B B' hc mem hx hy) hne
  apply ne
  rw [leibniz B B' hc mem,map_sub,symmetric D hc mem ker hx hy,sub_self]

theorem criterion : ∃! D : LieDerivation ℝ H H, Shear N B B' D := by
  have hh : Shear N B B' (derivation B B' hc mem) := by
    refine ⟨fun x => ?_,mem,kills_second B B' V hc mem test⟩
    change B' (B.symm x) = x + delta B B' x
    rw [delta_apply,add_sub_cancel]
  exact ⟨_,hh,fun _ h => h.unique hh⟩

end QINilpotent.PaperI.Ambiguity
