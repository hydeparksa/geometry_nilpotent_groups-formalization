module

public import QINilpotent.PaperII.Neutral.Triangular

/-! Reindexing the shifted boundary in degree n + s. -/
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

noncomputable def reindex (h : n = m) : Chain L n ≃ₗ[ℝ] Chain L m :=
  h ▸ LinearEquiv.refl ℝ (Chain L n)

omit [FiniteDimensional ℝ L] in
theorem reindex_part (h : n = m) : reindex h C ∈ part N m ↔ C ∈ part N n := by
  subst m
  rfl

theorem reindex_insert (h : n = m) (x : L) (C : Chain L n) :
    reindex (congrArg Nat.succ h) (insertAt n x C) = insertAt m x (reindex h C) := by
  subst m
  rfl

theorem reindex_boundary (H : Stratified e D i c) (h : n = m) (C : Chain L (n+1)) :
    boundaryMap H m (reindex (congrArg Nat.succ h) C) = reindex h (boundaryMap H n C) := by
  subst m
  rfl

noncomputable def pileSucc (n : ℕ) (p : Fin s → L) :
    Chain L (n+1) →ₗ[ℝ] Chain L (n+s+1) :=
  (reindex (Nat.succ_add n s)).toLinearMap.comp (pile (n+1) p)

theorem pileSucc_step (p : Fin (s+1) → L) (C : Chain L (n+1)) :
    pileSucc n p C = insertAt (n+s+1) (p 0) (pileSucc n (Fin.tail p) C) :=
  reindex_insert (Nat.succ_add n s) (p 0) _

noncomputable def closedChains (H : Stratified e D i c) : (n : ℕ) → Submodule ℝ (Chain L n)
  | 0 => ⊤
  | k+1 => LinearMap.ker (boundaryMap H k)

theorem reindex_closed (h : n = m) :
    reindex h C ∈ closedChains H m ↔ C ∈ closedChains H n := by
  subst m
  rfl

theorem closed_succ {B : Chain L (n+1)} :
    B ∈ closedChains H (n+1) ↔ boundaryMap H n B = 0 := LinearMap.mem_ker

theorem closed_pile_succ {B : Chain L (n+1)} :
    pile (n+1) p B ∈ closedChains H (n+1+s) ↔ boundaryMap H (n+s) (pileSucc n p B) = 0 :=
  (reindex_closed (H := H) (C := pile (n+1) p B) (Nat.succ_add n s)).symm.trans closed_succ

theorem boundary_insert_shift (H : Stratified e D i c) (hd : m = n+1)
    (v : Fin m → L) (h : absorbs e x v) :
    boundaryMap H (n+1) (insertAt (n+1) x (reindex hd (simple v))) =
      -insertAt n x (boundaryMap H n (reindex hd (simple v))) := by
  subst m
  exact boundary_insert H h

end QINilpotent.PaperII.Neutral
