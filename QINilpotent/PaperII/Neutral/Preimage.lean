module

public import QINilpotent.PaperII.Neutral.Maximum

/-! Only the maximal part of a primitive can contribute to a boundary of maximal weight. -/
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

theorem reindex_low (h : n = m) (hc : C ∈ levels A n (Iio t)) :
    reindex h C ∈ levels A m (Iio t) := by
  subst m
  exact hc

theorem boundary_level (H : Stratified e D i c) (lie : ∀ x y, A (e.ad x y) = e.ad (A x) (A y))
    {B : Chain L (n+1)} (hb : B ∈ level A (n+1) t) : boundaryMap H n B ∈ level A n t := by
  rw [eigen,← map_smul,← eigen.mp hb]
  apply ContinuousLinearMap.ext
  intro a
  rw [Homology.push_apply,boundary_apply,boundary_apply,Homology.push_apply,ce_pull H lie]

theorem boundary_low (H : Stratified e D i c) (lie : ∀ x y, A (e.ad x y) = e.ad (A x) (A y))
    {B : Chain L (n+1)} (hb : B ∈ levels A (n+1) (Iio t)) :
    boundaryMap H n B ∈ levels A n (Iio t) := by
  refine band_induction (motive := fun D => boundaryMap H n D ∈ levels A n (Iio t))
    hb (fun _ hr _ h => in_band hr (boundary_level H lie h)) ?_ ?_
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro E D he hd
    rw [map_add]
    exact Submodule.add_mem _ he hd

theorem Positive.preimage (h : Positive A p w) (hw : Below A N W) (hn : N ≤ eig A 0)
    (H : Stratified e D i c) (lie : ∀ x y, A (e.ad x y) = e.ad (A x) (A y))
    {B : Chain L (n+s+1)} (hb : B ∈ part (frame p ⊔ W) (n+s+1))
    (hm : boundaryMap H (n+s) B ∈ level A (n+s) (∑ j, w j)) :
    ∃ E ∈ part N (n+1), boundaryMap H (n+s) (pileSucc n p E) = boundaryMap H (n+s) B := by
  let f := reindex (L := L) (Nat.succ_add n s)
  obtain ⟨B',rfl⟩ := f.surjective B
  obtain ⟨F,hF,D,hD,rfl⟩ := Submodule.mem_sup.mp
    (h.decompose hw hn (n+1) ((reindex_part _).mp hb))
  obtain ⟨E,hE,rfl⟩ := Submodule.mem_map.mp hF
  have he : pileSucc n p E ∈ level A (n+s+1) (∑ j, w j) := by
    have move {a b : ℕ} (e : a = b) (C : Chain L a) (hc : C ∈ level A a (∑ j, w j)) :
        reindex e C ∈ level A b (∑ j, w j) := by subst b; exact hc
    exact move _ _ (h.maximal hn hE)
  refine ⟨E,hE,low_unique hm (boundary_level H lie he)
    (boundary_low H lie (reindex_low (Nat.succ_add n s) hD)) ?_⟩
  rw [map_add,map_add]
  rfl

end QINilpotent.PaperII.Neutral
