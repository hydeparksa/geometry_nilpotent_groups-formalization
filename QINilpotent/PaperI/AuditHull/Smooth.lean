module

public import QINilpotent.PaperI.AuditHull.Frame

/-! Joint smoothness of every iterated left derivative on each finite family of chart parameters. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric
open scoped ContDiff
variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {L M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}


variable (law : smoothLaw e) (out : smoothLaw d)
include law out

omit [FiniteDimensional ℝ L] in
theorem localFrame_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {u : P → L → M} (h : ContDiff ℝ ∞ (Function.uncurry u)) (n : ℕ) :
    ContDiff ℝ ∞ (fun z : (P × (Fin n → L)) × L => localFrame e d (u z.1.1) n z.1.2 z.2) := by
  induction n with
  | zero =>
    let Z := (P × (Fin 0 → L)) × L
    let a (z : Z) (t : L) := d.product (-u z.1.1 z.2,u z.1.1 (e.product (z.2,t)))
    have s : ContDiff ℝ ∞ (Function.uncurry a) := by
      have f : ContDiff ℝ ∞ (fun z : Z × L => z.1.1.1) := contDiff_fst.fst.fst
      have p := h.comp (f.prodMk contDiff_fst.snd)
      have q := h.comp (f.prodMk (ContDiff.comp (g := e.product) law (contDiff_fst.snd.prodMk contDiff_snd)))
      exact ContDiff.comp (g := d.product) out (p.neg.prodMk q)
    exact s.fderiv contDiff_const (by simp)
  | succ n ih =>
    let Z := (P × (Fin (n+1) → L)) × L
    let a (z : Z) (t : L) := localFrame e d (u z.1.1) n (Fin.tail z.1.2) (e.product (z.2,t))
    have s : ContDiff ℝ ∞ (Function.uncurry a) := by
      have f : ContDiff ℝ ∞ (fun z : Z × L => z.1.1.1) := contDiff_fst.fst.fst
      have p : ContDiff ℝ ∞ (fun z : Z × L => Fin.tail z.1.1.2) := by
        apply contDiff_pi.mpr
        intro j
        exact (contDiff_apply ℝ (fun _ => L) j.succ).comp contDiff_fst.fst.snd
      exact ih.comp ((f.prodMk p).prodMk (ContDiff.comp (g := e.product) law
        (contDiff_fst.snd.prodMk contDiff_snd)))
    exact (s.fderiv (contDiff_const (n := ∞)) (by simp)).clm_apply
      ((contDiff_apply ℝ (fun _ => L) 0).comp contDiff_fst.snd)

theorem localFrame_bound {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {u : P → L → M} (h : ContDiff ℝ ∞ (Function.uncurry u)) {K : Set P} (k : IsCompact K)
    (n : ℕ) : ∃ C : ℝ, ∀ p ∈ K, ∀ w : Fin n → L, ‖w‖ ≤ 1 →
      ‖localFrame e d (u p) n w 0‖ ≤ C := by
  have j : Continuous (fun z : P × (Fin n → L) => (z,(0:L))) :=
    continuous_id.prodMk continuous_const
  have hc := (localFrame_smooth law out h n).continuous.comp j
  obtain ⟨C,c⟩ := (k.prod (isCompact_closedBall (0 : Fin n → L) 1)).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨C,fun p a w m => c (p,w) ⟨a,by simpa only [mem_closedBall,dist_zero_right] using m⟩⟩

variable (A : Atlas L M)

theorem Atlas.left_bounds (n : ℕ) :
    ∃ C : ℝ, ∀ p : A.Param, ∀ w : Fin n → L, ‖w‖ ≤ 1 →
      ‖localFrame e d (value e d p) n w 0‖ ≤ C := by
  have b (i : Fin (A.count + 1)) :
      ∃ C : ℝ, ∀ p : ↥(A.params i), ∀ w : Fin n → L, ‖w‖ ≤ 1 →
        ‖localFrame e d (centred e d p.val) n w 0‖ ≤ C := by
    have cp : IsCompact (A.params i) := isCompact_pi_infinite fun _ => A.compact
    obtain ⟨C,c⟩ := localFrame_bound law out (u := centred e d (n := i.val))
      (centred_smooth law out) cp n
    exact ⟨C,fun p => c p.val p.property⟩
  choose C hC using b
  obtain ⟨D,u⟩ := (finite_range C).bddAbove
  exact ⟨D,fun p w m => (hC _ p.2 w m).trans (u (mem_range_self _))⟩

end QINilpotent.PaperI.Hull
