module

public import QINilpotent.PaperII.Carnot.Layers

/-! The descending filtration of a stratified algebra. In particular
the bracket of terms of weights at least j and k has weight at least
j+k, with the index in the filtration shifted by one. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def filtration (e : ExpChart G L) (i : V →ₗ[ℝ] L) (p : ℕ) :=
  ⨆ j : {n : ℕ // p ≤ n}, stratum e i j.val

variable {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}

theorem stratum_le_filtration {p j : ℕ} (h : p ≤ j) :
    stratum e i j ≤ filtration e i p :=
  le_iSup (fun k : {n : ℕ // p ≤ n} => stratum e i k.val) ⟨j,h⟩

theorem filtration_antitone : Antitone (filtration e i) := by
  intro p q hpq
  exact iSup_le fun j => stratum_le_filtration (hpq.trans j.property)

theorem filtration_split (e : ExpChart G L) (i : V →ₗ[ℝ] L) (p : ℕ) :
    filtration e i p = stratum e i p ⊔ filtration e i (p+1) := by
  apply le_antisymm _ (sup_le (stratum_le_filtration le_rfl) (filtration_antitone (Nat.le_succ p)))
  apply iSup_le
  rintro ⟨j,h⟩
  rcases h.eq_or_lt with rfl | lt
  · exact le_sup_left
  · exact (stratum_le_filtration lt).trans le_sup_right

namespace Stratified
variable (H : Stratified e D i c)

include H in
theorem start : filtration e i 0 = ⊤ := by
  apply top_unique
  rw [← H.total]
  exact iSup_le fun j => stratum_le_filtration (Nat.zero_le j)

include H in
theorem base (x : L) : x ∈ filtration e i 0 := by
  rw [H.start]
  exact Submodule.mem_top

include H in
theorem last : filtration e i c = ⊥ := by
  apply bot_unique
  exact iSup_le fun j => (H.higher_zero j.property).le

include H in
theorem ad_filtration {p q : ℕ} {x y : L} (hx : x ∈ filtration e i p)
    (hy : y ∈ filtration e i q) : e.ad x y ∈ filtration e i (p+q+1) := by
  unfold filtration at hx hy
  induction hx using Submodule.iSup_induction' _ with
  | zero => simp
  | add x z _ _ h g => rw [map_add,add_apply]; exact Submodule.add_mem _ h g
  | mem j x hj =>
    induction hy using Submodule.iSup_induction' _ with
    | zero => simp
    | add y z _ _ h g => rw [map_add]; exact Submodule.add_mem _ h g
    | mem k y hk =>
      exact stratum_le_filtration (Nat.succ_le_succ (Nat.add_le_add j.property k.property))
        (H.ad_mem hj hk)

theorem layer_vanish {p q : ℕ} {x : L} (hx : x ∈ filtration e i p) (h : q < p) :
    H.layer q x = 0 := by
  unfold filtration at hx
  induction hx using Submodule.iSup_induction' _ with
  | zero => exact map_zero _
  | add x y _ _ a b => rw [map_add,a,b,add_zero]
  | mem j x hj => exact H.layer_zero (h.trans_le j.property).ne' hj

theorem tail_mem {p : ℕ} {x : L} (hx : x ∈ filtration e i p) :
    x - H.layer p x ∈ filtration e i (p+1) := by
  rw [filtration_split] at hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  rwa [map_add,H.layer_eq ha,H.layer_vanish hb (Nat.lt_succ_self _),add_zero,add_sub_cancel_left]

theorem layer_kill (j : ℕ) (hj : j ≤ 2) (a b d f : L) :
    H.layer j (e.ad a (e.ad b (e.ad d f))) = 0 :=
  H.layer_vanish (H.ad_filtration (H.base _) (H.ad_filtration (H.base _)
    (H.ad_filtration (H.base _) (H.base _)))) (Nat.lt_succ_of_le hj)

end Stratified
end QINilpotent.PaperII
