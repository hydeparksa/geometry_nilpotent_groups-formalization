module

public import QINilpotent.PaperII.Neutral.Diagonal

/-! Why a homogeneous positive basis in increasing order is triangular. -/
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

omit [FiniteDimensional ℝ L]

theorem supported_layers (H : Stratified e D i c) {d : Fin s → ℕ}
    (hp : ∀ j, p j ∈ stratum e i (d j)) (hx : x ∈ frame p) {S : Set (Fin s)}
    (h : ∀ j, H.layer (d j) x ≠ 0 → j ∈ S) : x ∈ Submodule.span ℝ (p '' S) := by
  rw [← H.sum_layers x]
  apply Submodule.sum_mem
  intro k _
  by_cases hk : H.layer k x = 0
  · rw [hk]; exact Submodule.zero_mem _
  suffices frame p ≤ (Submodule.span ℝ (p '' S)).comap (H.layer k) from this hx
  apply frame_le
  intro j
  change H.layer k (p j) ∈ Submodule.span ℝ (p '' S)
  by_cases hd : d j = k
  · subst k
    rw [H.layer_eq (hp j)]
    exact Submodule.subset_span (mem_image_of_mem p (h j hk))
  · rw [H.layer_zero hd (hp j)]
    exact Submodule.zero_mem _

theorem ad_higher (H : Stratified e D i c) (hx : x ∈ stratum e i n)
    (hy : H.layer m (e.ad x y) ≠ 0) : n < m := by
  by_contra! h
  apply hy
  clear hy
  induction y using H.layer_induction with
  | zero => rw [map_zero,map_zero]
  | add y z f g => rw [map_add,map_add,f,g,zero_add]
  | mem k y cy => exact H.layer_zero (by omega) (H.ad_mem hx cy)

theorem triangular_of_order (H : Stratified e D i c) {d : Fin s → ℕ}
    (hp : ∀ j, p j ∈ stratum e i (d j)) (hd : Monotone d)
    (stable : FlagVolume.Stable e (frame p))
    (mixed : ∀ x ∈ frame p, ∀ y ∈ N, e.ad x y ∈ frame p) : Triangular e N p := by
  constructor
  · intro j k
    refine supported_layers H hp (stable _ (frame_mem p j) _ (frame_mem p k)) ?_
    intro a ha
    have eq : d j + d k + 1 = d a := by
      by_contra ne
      exact ha (H.layer_zero ne (H.ad_mem (hp j) (hp k)))
    exact ⟨hd.reflect_lt (by omega),hd.reflect_lt (by omega)⟩
  · intro j y hy
    refine supported_layers H hp (mixed _ (frame_mem p j) _ hy) ?_
    exact fun a ha => hd.reflect_lt (ad_higher H (hp j) ha)

end QINilpotent.PaperII.Neutral
