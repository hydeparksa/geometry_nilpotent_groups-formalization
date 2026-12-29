module

public import QINilpotent.PaperI.MarkPiece.Second

/-! The maps from the intrinsic layers to the ordinary layers and their compatibility. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
    {U : Type*} [AddCommGroup U] [Module ℝ U]
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} (A : L →ₗ[ℝ] H)
variable {W : Type*} [AddCommGroup W] [Module ℝ W]
variable {Y Z : Type*} [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (V : Piece N (second N) U) (T : Piece (second N) (third N) W)
    (p : H →ₗ[ℝ] Y) (q : H →ₗ[ℝ] Z) (γ : Y →ₗ[ℝ] Y →ₗ[ℝ] Z)
    (kill : ∀ a b : H, p ⁅a,b⁆ = 0) (br : ∀ a b : H, q ⁅a,b⁆ = γ (p a) (p b))

theorem second_derived (N : LieIdeal ℝ H) : second N ≤ layer H 1 := by
  rw [layer,LieModule.lowerCentralSeries_succ,LieModule.lowerCentralSeries_zero]
  exact LieSubmodule.mono_lie le_top le_top

theorem kill_bracket (I J : LieIdeal ℝ H)
    (h : ∀ a ∈ I, ∀ b ∈ J, p ⁅a,b⁆ = 0) (x : H) (hx : x ∈ ⁅I,J⁆) : p x = 0 := by
  suffices hi : (⁅I,J⁆ : LieIdeal ℝ H).toSubmodule ≤ LinearMap.ker p from hi hx
  rw [LieSubmodule.lieIdeal_oper_eq_linear_span',Submodule.span_le]
  rintro _ ⟨a,ha,b,hb,rfl⟩
  exact h a ha b hb

include kill

theorem kill_second (N : LieIdeal ℝ H) (x : H) (hx : x ∈ second N) : p x = 0 :=
  kill_bracket p N N (fun a _ b _ => kill a b) x hx

theorem action_zero (a : L) (v : U) : (p.comp V.s) (V.act A a v) = 0 := by
  rw [V.act_apply,LinearMap.comp_apply,V.descend p (kill_second p kill N) _
    (N.lie_mem (V.mem v)),kill]

include br in
theorem compatible (u v : U) :
    (q.comp T.s) (beta V T u v) = γ ((p.comp V.s) u) ((p.comp V.s) v) := by
  have ht : ∀ x ∈ third N, q x = 0 := kill_bracket q N (second N)
    (fun a _ b hb => by rw [br,kill_second p kill N b hb,map_zero])
  rw [beta_apply,LinearMap.comp_apply,T.descend q ht _ (LieSubmodule.lie_mem_lie
    (V.mem u) (V.mem v)),br]
  rfl

end QINilpotent.PaperI.Mark
