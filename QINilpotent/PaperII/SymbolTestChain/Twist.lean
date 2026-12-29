module

public import QINilpotent.PaperII.SymbolTestChain.Smooth
public import QINilpotent.PaperII.SymbolTestChain.Insert

/-! A horizontal character anticommutes with the cochain differential.
Consequently the boundary of an insertion into a cycle in the ideal is again
a cycle in the ideal. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Homology Neutral Weak
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {m n j : ℕ} {x y : L} {ξ η : L →L[ℝ] ℝ}
    {C : Chain L n} {B : Chain L (n+1)} {u : Fin n → L}
variable {G V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {u₁ u₂ : G → Form L n}

theorem exterior_axis (H : Stratified e D i c) (α : V →L[ℝ] ℝ) (a : Form L n) :
    exterior e (fun x => α (H.horizontal.p x) • a) =
      (fun x => α (H.horizontal.p x) • ce e a) + fun _ => wedge (axis H α) a := by
  funext x
  have t := Forms.product (u := fun _ => a) H (smooth_axis H α) contDiff_const x
  rw [Forms.invariant H,gradient_axis] at t
  exact t

theorem ce_axis (H : Stratified e D i c) (α : V →L[ℝ] ℝ) (a : Form L n) :
    ce e (wedge (axis H α) a) = -wedge (axis H α) (ce e a) := by
  have h (m : ℕ) (b : Form L m) : smooth e (fun x => α (H.horizontal.p x) • b) :=
    ContDiff.smul (smooth_axis H α) contDiff_const
  have z := square_zero H (h n a)
  rw [exterior_axis H,exterior_add (u₂ := fun _ => wedge (axis H α) a) H (h _ _)
    contDiff_const,exterior_axis H,Forms.invariant H] at z
  have t := congrFun z 1
  simp only [Pi.add_apply,show ce e (ce e a) = 0 from ce_closed H a,smul_zero,zero_add,
    Pi.zero_apply] at t
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans t)

theorem boundary_cap (H : Stratified e D i c) (α : V →L[ℝ] ℝ) (D : Chain L (n+2)) :
    cap (axis H α) n (boundaryMap H (n+1) D) =
      -boundaryMap H n (cap (axis H α) (n+1) D) := by
  apply ContinuousLinearMap.ext
  intro b
  rw [cap_apply,boundary_apply,ce_axis H,map_neg]
  rfl

theorem cycle_insert (H : Stratified e D i c) (α : V →L[ℝ] ℝ)
    (a : axis H α x = 1) (k : cap (axis H α) n B = 0) (h : Cycle e B) :
    cap (axis H α) n (boundaryMap H _ (insertAt _ x B)) = 0 := by
  rw [boundary_cap,cap_insert_id a k,(cycle_iff H).mp h]
  exact ContinuousLinearMap.ext fun _ => neg_zero (G := ℝ)

end SymbolTest

end QINilpotent.PaperII
