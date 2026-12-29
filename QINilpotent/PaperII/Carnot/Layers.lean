module

public import QINilpotent.PaperII.Carnot.Stratification
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Projection

/-! The layers are independent because dilation by two acts on them
with distinct eigenvalues. We use the associated projections on the
ambient vector space, also when a layer vanishes. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def Dilations.linear (D : Dilations G) (e : ExpChart G L) (r : ℝ) :
    L →L[ℝ] L :=
  if hr : 0 < r then e.logHom e (D.δ r).toMonoidHom (D.continuous hr) else 0

theorem Dilations.linear_exp (D : Dilations G) (e : ExpChart G L) {r : ℝ} (hr : 0 < r) (x : L) :
    e.exp (D.linear e r x) = D.δ r (e.exp x) := by
  rw [linear,dite_eq_left hr]
  exact e.exp_logHom e (D.δ r).toMonoidHom (D.continuous hr) x

variable [IsTopologicalGroup G] {e : ExpChart G L} {i : V →ₗ[ℝ] L}
    {D : Dilations G} {c : ℕ}

namespace Stratified
variable (H : Stratified e D i c)

include H in
theorem linear_ad {r : ℝ} (hr : 0 < r) (x y : L) :
    D.linear e r (e.ad x y) = e.ad (D.linear e r x) (D.linear e r y) := by
  rw [Dilations.linear,dite_eq_left hr]
  exact ExpChart.logHom_ad H.smooth H.smooth _ _ x y

include H in
theorem linear_first {r : ℝ} (hr : 0 < r) (v : V) : D.linear e r (i v) = r • i v := by
  apply e.exp.injective
  rw [D.linear_exp e hr,H.scale hr,map_smul]

include H in
theorem weight {j : ℕ} {x : L} (hx : x ∈ stratum e i j) {r : ℝ} (hr : 0 < r) :
    D.linear e r x = (r^(j+1)) • x := by
  induction j generalizing x with
  | zero =>
    rw [stratum] at hx
    obtain ⟨v,rfl⟩ := hx
    rw [H.linear_first hr,pow_one]
  | succ j ih =>
    rw [stratum] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v,y,hy,rfl⟩ := hx
      rw [H.linear_ad hr,H.linear_first hr,ih hy,map_smul e.ad,smul_apply,map_smul,
        smul_smul,pow_succ' r (j+1)]
    | zero => simp
    | add x y _ _ h g => rw [map_add,h,g,smul_add]
    | smul a x _ h => rw [map_smul,h,smul_comm]

include H in
theorem independent : iSupIndep (stratum e i) := by
  let a := fun j : ℕ => (2 : ℝ)^(j+1)
  have inj : Function.Injective a := fun _ _ h =>
    Nat.succ.inj ((pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective h)
  apply ((End.eigenspaces_iSupIndep (D.linear e 2).toLinearMap).comp inj).mono
  intro j x hx
  exact End.mem_eigenspace_iff.mpr (H.weight hx (by norm_num : (0 : ℝ) < 2))

include H in
theorem complement (j : ℕ) :
    IsCompl (stratum e i j) (⨆ k, ⨆ _ : k ≠ j, stratum e i k) := by
  refine ⟨H.independent j,codisjoint_iff.mpr (top_unique ?_)⟩
  rw [← H.total]
  apply iSup_le
  intro k
  by_cases h : k = j
  · rw [h]; exact le_sup_left
  · exact (le_iSup₂ (f := fun a (_ : a ≠ j) => stratum e i a) k h).trans le_sup_right

noncomputable def layer (j : ℕ) : L →ₗ[ℝ] L :=
  (stratum e i j).projection _ (H.complement j)

theorem layer_mem (j : ℕ) (x : L) : H.layer j x ∈ stratum e i j :=
  Submodule.projection_apply_mem (H.complement j) _

theorem layer_eq {j : ℕ} {x : L} (hx : x ∈ stratum e i j) : H.layer j x = x :=
  Submodule.projection_apply_of_mem_left (H.complement j) hx

theorem layer_zero {j k : ℕ} {x : L} (h : j ≠ k) (hx : x ∈ stratum e i j) :
    H.layer k x = 0 :=
  (Submodule.projection_apply_eq_zero_iff (H.complement k)).mpr ((le_iSup₂ (f := fun a (_ : a ≠ k) => stratum e i a) j h) hx)

theorem layer_scale (j : ℕ) {r : ℝ} (hr : 0 < r) (x : L) :
    H.layer j (D.linear e r x) = (r^(j+1)) • H.layer j x := by
  induction x using H.layer_induction with
  | mem k x hx =>
    rw [H.weight hx hr,map_smul]
    by_cases h : k = j
    · rw [h]
    · rw [H.layer_zero h hx,smul_zero,smul_zero]
  | zero => simp
  | add x y a b => rw [map_add,map_add,a,b,map_add,smul_add]

end Stratified
end QINilpotent.PaperII
