module

public import QINilpotent.PaperI.RowCosts.Moment
public import QINilpotent.PaperI.ScaleSmall.Segment

/-! Moment estimates for operations on based intervals in Paper I §4. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

structure Bound (K : ℝ≥0∞ → ℝ) (x : Hilbert μ) : Prop where
  all : All x
  le : ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → size p x ≤ K p

namespace Bound
variable {K J : ℝ≥0∞ → ℝ} {x y : Hilbert μ} {p : ℝ≥0∞}

theorem of_poly (h : PolyMoments μ x) : Bound (fun p => size p x) x :=
  ⟨h.all, fun _ _ _ => le_rfl⟩

theorem poly (h : Bound K x) (hK : Allowance K) : PolyMoments μ x :=
  ⟨h.all, hK.cost.mono h.le⟩

theorem mono (h : Bound K x) (hK : ∀ p, K p ≤ J p) : Bound J x :=
  ⟨h.all, fun p hp ht => (h.le p hp ht).trans (hK p)⟩

theorem norm (h : Bound K x) : ‖x‖ ≤ K 2 := by
  rw [← size_two]
  exact h.le _ le_rfl (by simp)

theorem add (h : Bound K x) (j : Bound J y) : Bound (fun p => K p + J p) (x+y) :=
  ⟨h.all.add j.all, fun p hp ht =>
    (size_add h.all (le_trans (by norm_num) hp) ht _).trans
      (add_le_add (h.le p hp ht) (j.le p hp ht))⟩

theorem sub (h : Bound K x) (j : Bound J y) : Bound (fun p => K p + J p) (x-y) :=
  ⟨h.all.sub j.all, fun p hp ht =>
    (size_sub h.all (le_trans (by norm_num) hp) ht _).trans
      (add_le_add (h.le p hp ht) (j.le p hp ht))⟩

theorem smul (h : Bound K x) (t : ℝ) : Bound (fun p => |t| * K p) (t • x) := by
  refine ⟨h.all.smul t, fun p hp ht => ?_⟩
  rw [size_smul]
  exact mul_le_mul_of_nonneg_left (h.le _ hp ht) (abs_nonneg _)

theorem scale (h : Bound K x) {t : ℝ} (ht : 0 ≤ t) :
    Bound (fun p => t * K p) (t • x) :=
  (h.smul t).mono fun _ => by rw [abs_of_nonneg ht]

theorem zero : Bound (fun _ => 0) (0 : Hilbert μ) :=
  ⟨All.zero, fun p _ _ => (Scaling.zero p).le⟩

theorem level (h : Bound K x) (hp : 2 ≤ p) (ht : p ≠ ∞) : x ∈ Level μ p (K p) :=
  le_trans (mem_level (h.all p ht)) (ENNReal.ofReal_le_ofReal (h.le p hp ht))

theorem of_level [IsFiniteMeasure μ]
    (h : ∀ p, 2 ≤ p → p ≠ ∞ → x ∈ Level μ p (K p))
    (hK : ∀ p, 2 ≤ p → p ≠ ∞ → 0 ≤ K p) : Bound K x := by
  refine ⟨?_, fun p hp ht => level_le (h _ hp ht) (hK _ hp ht)⟩
  intro p ht
  rcases le_total 2 p with hp | hp
  · exact level_finite (h _ hp ht)
  · exact (Lp.memLp _).mono_exponent hp

theorem limit [IsFiniteMeasure μ] {α : Type*} {f : Filter α} [f.NeBot]
    {u : α → Hilbert μ} (h : Tendsto u f (𝓝 x)) (hu : ∀ᶠ i in f, Bound K (u i)) :
    Bound K x := by
  obtain ⟨i,hi⟩ := hu.exists
  exact of_level
    (fun p hp ht => level_closed.mem_of_tendsto h (hu.mono fun _ hi => hi.level hp ht))
    (fun p hp ht => (positive _ _).trans (hi.le _ hp ht))

end Bound

end QINilpotent.PaperI.Areas
