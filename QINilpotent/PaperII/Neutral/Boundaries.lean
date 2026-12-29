module

public import QINilpotent.PaperII.Neutral.Data

/-! The primitive of a maximal boundary may be taken to be maximal. -/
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

namespace Resolution

variable (h : Resolution e A M N p w)
include h

theorem bounds (H : Stratified e D i c) (n : ℕ) :
    boundsOn H M (n+s) ⊓ level A (n+s) (∑ j, w j) =
      (boundsOn H N n).map (pile n p) := by
  obtain ⟨W,nw,hw,rfl⟩ := h.full
  apply le_antisymm
  · rintro _ ⟨⟨B,hB,rfl⟩,hm⟩
    obtain ⟨E,hE,eq⟩ := h.positive.preimage hw h.neutral H h.lie hB hm
    refine ⟨(-1 : ℝ)^s • boundaryMap H n E,Submodule.smul_mem _ _ ⟨_,hE,rfl⟩,?_⟩
    rw [map_smul,← h.triangular.boundary H hE,eq]
  · rintro _ ⟨_,⟨E,hE,rfl⟩,rfl⟩
    have hc : pileSucc n p E ∈ part (frame p ⊔ W) (n+s+1) :=
      (reindex_part (Nat.succ_add n s)).mpr
        (pile_mem (fun j => Submodule.mem_sup_left (frame_mem p j))
          (part_mono (nw.trans le_sup_right) (n+1) hE))
    refine ⟨?_,h.positive.maximal h.neutral (boundary_part H h.stable hE)⟩
    refine ⟨((-1 : ℝ)^s)⁻¹ • pileSucc n p E, Submodule.smul_mem _ _ hc,?_⟩
    rw [map_smul,h.triangular.boundary H hE,inv_smul_smul₀ (by positivity)]

theorem reflects (H : Stratified e D i c) (hC : C ∈ part N n) :
    pile n p C ∈ boundsOn H M (n+s) ↔ C ∈ boundsOn H N n := by
  constructor
  · intro hm
    have hm' : pile n p C ∈ boundsOn H M (n+s) ⊓ level A (n+s) (∑ j, w j) :=
      ⟨hm,h.positive.maximal h.neutral hC⟩
    obtain ⟨E,hE,eq⟩ := (h.bounds H n).le hm'
    rwa [← pile_inj h.independent h.disjoint (bounds_le H h.stable _ hE).1 hC eq]
  · exact fun hb => ((h.bounds H n).ge (Submodule.mem_map_of_mem hb)).1

end Resolution

end QINilpotent.PaperII.Neutral
