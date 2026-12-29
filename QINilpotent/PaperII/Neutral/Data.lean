module

public import QINilpotent.PaperII.Neutral.Preimage

/-! Positive frames in a subalgebra and the maximal cycles. -/
@[expose] public section
namespace QINilpotent.PaperII.Neutral
open Module Forms Homology Cut Set
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {m n s : ℕ} {x y : L} {M N P : Submodule ℝ L}
    {C : Chain L n} {u : Fin n → L} {p : Fin s → L}
    {G V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    {A : L →L[ℝ] L} {r t : ℝ} {w : Fin s → ℝ} {W : Submodule ℝ L}

structure Resolution (e : ExpChart G L) (A : L →L[ℝ] L) (M N : Submodule ℝ L)
    (p : Fin s → L) (w : Fin s → ℝ) : Prop where
  lie : ∀ x y, A (e.ad x y) = e.ad (A x) (A y)
  positive : Positive A p w
  triangular : Triangular e N p
  independent : LinearIndependent ℝ p
  disjoint : Disjoint (frame p) N
  stable : FlagVolume.Stable e N
  neutral : N ≤ eig A 0
  full : ∃ W, N ≤ W ∧ Below A N W ∧ frame p ⊔ W = M

noncomputable def cyclesOn (H : Stratified e D i c) (M : Submodule ℝ L) (n : ℕ) :=
  part M n ⊓ closedChains H n

noncomputable def boundsOn (H : Stratified e D i c) (M : Submodule ℝ L) (n : ℕ) :=
  (part M (n+1)).map (boundaryMap H n)

theorem bounds_le (H : Stratified e D i c) (hs : FlagVolume.Stable e M) (n : ℕ) :
    boundsOn H M n ≤ cyclesOn H M n := by
  rintro _ ⟨B,hB,rfl⟩
  refine ⟨boundary_part H hs hB,?_⟩
  cases n with
  | zero => exact Submodule.mem_top
  | succ n => exact closed_succ.mpr ((cycle_iff H).mp (boundary_cycle H B))

namespace Resolution

variable (h : Resolution e A M N p w)
include h

theorem maximal (n : ℕ) :
    part M (n+s) ⊓ level A (n+s) (∑ j, w j) = (part N n).map (pile n p) := by
  obtain ⟨W,nw,hw,rfl⟩ := h.full
  exact h.positive.maximum hw h.neutral nw n

theorem cycles (H : Stratified e D i c) (n : ℕ) :
    cyclesOn H M (n+s) ⊓ level A (n+s) (∑ j, w j) =
      (cyclesOn H N n).map (pile n p) := by
  apply le_antisymm
  · rintro C ⟨⟨hc,hz⟩,hv⟩
    obtain ⟨B,hB,rfl⟩ := (h.maximal n).le (show C ∈ part M (n+s) ⊓ level A _ (∑ j, w j)
      from ⟨hc,hv⟩)
    exact ⟨B,⟨hB,(h.triangular.closed_iff H h.independent h.disjoint h.stable hB).mp hz⟩,rfl⟩
  · rintro _ ⟨B,⟨hB,hz⟩,rfl⟩
    obtain ⟨hc,hv⟩ := (h.maximal n).ge (Submodule.mem_map_of_mem hB)
    exact ⟨⟨hc,(h.triangular.closed_iff H h.independent h.disjoint h.stable hB).mpr hz⟩,hv⟩

end Resolution

end QINilpotent.PaperII.Neutral
