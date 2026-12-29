module

public import QINilpotent.PaperI.ThresholdCuts.Cross

/-! Omitting all late periodic summands imposes countably many closed orthogonality conditions. The allowed subspaces increase to a dense union. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold.Strips.Law
open Cuts Mark Examples.Heis
open scoped RealInnerProductSpace ENNReal
variable {R : ℕ → ℝ} (L : Law R)

noncomputable def allowed (j : ℕ) : Space L.S where
  W := ⨅ i : {i // j ≤ i}, (L.modes i).Wᗮ
  closed := by
    rw [Submodule.coe_iInf]
    exact isClosed_iInter fun i => (L.modes i).W.isClosed_orthogonal
  stable g x hx := by
    rw [Submodule.mem_iInf] at hx ⊢
    exact fun i => (L.modes i).perp.stable g x (hx i)

theorem allowed_mem (j : ℕ) {u : Hilbert L.μ} :
    u ∈ (L.allowed j).W ↔ ∀ i ≥ j, u ∈ (L.modes i).Wᗮ := by
  change u ∈ ⨅ i : {i // j ≤ i}, (L.modes i).Wᗮ ↔ _
  rw [Submodule.mem_iInf]
  exact ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h i i.property⟩

theorem allowed_maps (j : ℕ) (M : Space L.S) : MapsTo M.P (L.allowed j).W (L.allowed j).W := by
  intro u hu
  refine (L.allowed_mem j).mpr fun i hi => (Submodule.mem_orthogonal _ _).mpr ?_
  intro x hx
  rw [← M.symm]
  exact (Submodule.mem_orthogonal _ _).mp ((L.allowed_mem _).mp hu i hi) _
    (L.maps i M hx)

theorem exclude {i j : ℕ} (h : j ≤ i) : (L.allowed j).W ≤ (L.modes i).Wᗮ :=
  fun _ hu => (L.allowed_mem _).mp hu _ h

theorem increasing : Monotone fun j => (L.allowed j).W := by
  intro j k hjk u hu
  exact (L.allowed_mem _).mpr fun i hi => L.exclude (hjk.trans hi) hu

variable (ge : ∀ i, 1 ≤ R i) (irr : ∀ i j, i ≠ j → Irrational (R i / R j))
include ge irr

theorem allow {i j : ℕ} (h : i < j) : (L.modes i).W ≤ (L.allowed j).W := by
  intro u hu
  exact (L.allowed_mem _).mpr fun k hk => L.orth ge irr i k (ne_of_lt (h.trans_le hk)) hu

theorem approximates (u : Hilbert L.μ) :
    Tendsto (fun j => (L.allowed j).P u) atTop (𝓝 u) := by
  let A := fun j => (L.allowed j).W
  apply Submodule.starProjection_tendsto_self A L.increasing u
  rw [top_le_iff,Submodule.topologicalClosure_eq_top_iff,Submodule.eq_bot_iff]
  intro x hx
  have h (i : ℕ) : x ∈ (L.modes i).Wᗮ :=
    Submodule.orthogonal_le ((L.allow ge irr (Nat.lt_succ_self i)).trans
      (le_iSup A (i+1))) hx
  have hx' : x ∈ (L.allowed 0).W := (L.allowed_mem _).mpr (fun i _ => h i)
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hx x ((le_iSup A 0) hx'))

end Threshold.Strips.Law

end QINilpotent.PaperI
