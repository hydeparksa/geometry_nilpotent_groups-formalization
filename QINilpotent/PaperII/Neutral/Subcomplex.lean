module

public import QINilpotent.PaperII.Neutral.Intertwine
public import QINilpotent.PaperII.Cut.Layer

/-! The boundary preserves the chains of a subalgebra. -/
@[expose] public section
namespace QINilpotent.PaperII.Neutral
open Module Forms Homology
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {m n s : ℕ} {x y : L} {M N P : Submodule ℝ L}
    {C : Chain L n} {u : Fin n → L} {p : Fin s → L}
    {G V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}

theorem boundary_pairs (H : Stratified e D i c) (v : Fin (n+2) → L) :
    boundaryMap H (n+1) (simple v) =
      (-1 : ℝ) • ∑ j : Fin (n+1), ∑ k ≥ j, (((-1 : ℤ)^(j.val+k.val) : ℤ) : ℝ) •
        simple (Matrix.vecCons (e.ad (v j.castSucc) (v k.succ))
          (k.removeNth (j.castSucc.removeNth v))) := by
  apply ContinuousLinearMap.ext
  intro a
  rw [boundary_apply,simple_apply,ce_apply H,smul_apply,neg_one_smul]
  simp only [terms,sum_apply,smul_apply,Int.cast_smul_eq_zsmul,simple_apply]

theorem boundary_part (H : Stratified e D i c) (h : FlagVolume.Stable e N)
    {B : Chain L (n+1)} (hB : B ∈ part N (n+1)) :
    boundaryMap H n B ∈ part N n := by
  cases n with
  | zero => rw [part_zero]; trivial
  | succ n =>
    suffices part N (n+2) ≤ (part N (n+1)).comap (boundaryMap H (n+1)) from this hB
    apply part_le
    intro v hv
    change boundaryMap H (n+1) (simple v) ∈ part N (n+1)
    rw [boundary_pairs]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun j _ =>
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (simple_mem ?_)))
    intro i
    cases i using Fin.cases with
    | zero => exact h _ (hv _) _ (hv _)
    | succ i => exact hv _

theorem Triangular.closed_iff (h : Triangular e N p) (H : Stratified e D i c)
    (hi : LinearIndependent ℝ p) (hd : Disjoint (frame p) N) (hs : FlagVolume.Stable e N)
    (hc : C ∈ part N n) : pile n p C ∈ closedChains H (n+s) ↔ C ∈ closedChains H n := by
  cases n with
  | zero => exact iff_of_true (h.closed_empty H C) Submodule.mem_top
  | succ n =>
    rw [closed_pile_succ,h.boundary H hc,closed_succ]
    constructor
    · intro hz
      have hz' := (smul_eq_zero.mp hz).resolve_left (by positivity)
      exact pile_inj hi hd (boundary_part H hs hc) (Submodule.zero_mem _)
        (hz'.trans (map_zero _).symm)
    · intro hz
      rw [hz,map_zero,smul_zero]

end QINilpotent.PaperII.Neutral
