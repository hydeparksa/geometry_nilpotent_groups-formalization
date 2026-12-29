module

public import QINilpotent.PaperII.Neutral.Degree

/-! The boundary of the shifted complex is the neutral boundary with the usual sign. -/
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

theorem Triangular.boundary_simple (h : Triangular e N p) (H : Stratified e D i c)
    {v : Fin (n+1) → L} (hv : ∀ j, v j ∈ N) :
    boundaryMap H (n+s) (pileSucc n p (simple v)) =
      (-1 : ℝ)^s • pile n p (boundaryMap H n (simple v)) := by
  induction s with
  | zero =>
    rw [pow_zero,one_smul]
    rfl
  | succ s ih =>
    have t : boundaryMap H (n+(s+1)) (pileSucc n p (simple v)) =
        -insertAt (n+s) (p 0) (boundaryMap H (n+s) (pileSucc n (Fin.tail p) (simple v))) := by
      rw [pileSucc_step]
      have r : pileSucc n (Fin.tail p) (simple v) =
          reindex (Nat.succ_add n s) (simple (nest v (Fin.tail p))) :=
        congrArg (reindex (Nat.succ_add n s)) (pile_simple _ _)
      rw [r]
      exact boundary_insert_shift H _ _ (h.first hv)
    rw [t,ih h.tail,map_smul,chain_neg,smul_smul,← pow_succ',pile_step]

theorem Triangular.boundary (h : Triangular e N p) (H : Stratified e D i c)
    {B : Chain L (n+1)} (hB : B ∈ part N (n+1)) :
    boundaryMap H (n+s) (pileSucc n p B) = (-1 : ℝ)^s • pile n p (boundaryMap H n B) :=
  part_ext (f := (boundaryMap H (n+s)).comp (pileSucc n p))
    (g := (-1 : ℝ)^s • (pile n p).comp (boundaryMap H n))
    (fun _ hv => h.boundary_simple H hv) hB

theorem closed_insert (h : absorbs e x u) (hz : simple u ∈ closedChains H n) :
    insertAt n x (simple u) ∈ closedChains H (n+1) := by
  rw [closed_succ]
  cases n with
  | zero => exact boundary_zero H _
  | succ n => rw [boundary_insert H h,closed_succ.mp hz,map_zero,chain_neg,smul_zero]

theorem Triangular.closed_empty (h : Triangular e N p) (H : Stratified e D i c) (B : Chain L 0) :
    pile 0 p B ∈ closedChains H (0+s) := by
  have help (u : Fin 0 → L) : pile 0 p (simple u) ∈ closedChains H (0+s) := by
    induction s with
    | zero => exact Submodule.mem_top
    | succ s ih =>
      have hz := ih h.tail
      rw [pile_simple] at hz
      rw [pile_step,pile_simple]
      exact closed_insert (h.first fun j => j.elim0) hz
  have hall : part N 0 ≤ (closedChains H (0+s)).comap (pile 0 p) :=
    part_le fun u _ => help u
  exact hall (by rw [part_zero]; trivial : B ∈ part N 0)

end QINilpotent.PaperII.Neutral
