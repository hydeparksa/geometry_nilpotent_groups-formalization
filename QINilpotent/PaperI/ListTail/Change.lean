module

public import QINilpotent.PaperI.ListTail.Shape

/-! The deterministic stopping argument. At a fixed sample point take the first
index at which restriction of the inputs changed an output. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y H Z : Ω → ℝ} {a b C : ℝ} {p : ℝ≥0∞}

namespace Shape

variable (q : Shape) (s : Finset ℤ) (f g : ℤ → ℝ)

def tail (s : Finset ℤ) (i : ℤ) := s.filter (i ≤ ·)

noncomputable def trunc (q : Shape) (s : Finset ℤ) (f : ℤ → ℝ) :=
  peak s (fun i => q.read (tail s i) f)

theorem trunc_nonneg : 0 ≤ q.trunc s f := peak_nonneg _ _

theorem read_le_trunc : q.read s f ≤ q.trunc s f := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · cases q <;> simp [trunc,read]
  have e : tail s (s.min' hs) = s :=
    Finset.filter_true_of_mem fun i hi => s.min'_le i hi
  simpa only [e,trunc] using! le_peak (fun i => q.read (tail s i) f) (s.min'_mem hs)

theorem square_trunc : square.trunc s f = square.read s f := by
  refine le_antisymm (peak_le (square.nonneg _ _) fun i _ => ?_) (square.read_le_trunc _ _)
  rw [← sq_le_sq₀ (square.nonneg _ _) (square.nonneg _ _),read_sq,read_sq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => sq_nonneg _)

theorem truncate_diff (i : ℤ) {t : ℝ} (ht : 0 ≤ t)
    (bound : ∀ j ∈ s, t < q.read (tail s j) f → f j = g j) :
    q.read (tail s i) (fun j => f j - g j) ≤ t + q.trunc s g := by
  let R := (tail s i).filter (fun j => f j ≠ g j)
  rcases R.eq_empty_or_nonempty with e|r
  · apply (q.le_total _ _).trans
    have same (j : ℤ) (hj : j ∈ tail s i) : f j = g j := by
      by_contra hn
      have ne : R.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨hj,hn⟩⟩
      exact ne.ne_empty e
    rw [Finset.sum_eq_zero fun j hj => by rw [same j hj,sub_self,abs_zero]]
    exact add_nonneg ht (q.trunc_nonneg _ _)
  let k := R.min' r
  have hk : k ∈ R := R.min'_mem r
  obtain ⟨lk,dk⟩ := Finset.mem_filter.mp hk
  obtain ⟨ks,ik⟩ := Finset.mem_filter.mp lk
  have le : q.read (tail s k) f ≤ t := le_of_not_gt fun h => dk (bound k ks h)
  have sub : tail s k ⊆ tail s i := by
    intro j h
    obtain ⟨sj,kj⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨sj,ik.trans kj⟩
  have van (j : ℤ) (hj : j ∈ tail s i) (hn : j ∉ tail s k) : f j = g j := by
    by_contra hne
    have e : k ≤ j := R.min'_le j (Finset.mem_filter.mpr ⟨hj,hne⟩)
    exact hn (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,e⟩)
  have eq : q.read (tail s i) (fun j => f j - g j) =
      q.read (tail s k) (fun j => f j - g j) := by
    cases q with
    | scalar =>
      exact congrArg abs (Finset.sum_subset sub (fun j hj hn => sub_eq_zero.mpr (van j hj hn))).symm
    | square =>
      exact congrArg Real.sqrt (Finset.sum_subset sub (fun j hj hn => by
        simp [van j hj hn])).symm
  rw [eq]
  exact (q.triangle _ _ _).trans
    (add_le_add le (le_peak (fun j => q.read (tail s j) g) ks))

theorem stopping {t : ℝ} (ht : 0 ≤ t)
    (bound : ∀ j ∈ s, t < q.read (tail s j) f → f j = g j) :
    max (q.trunc s f - t) 0 ≤ 2 * q.trunc s g := by
  have hn := q.trunc_nonneg s g
  refine max_le (sub_le_iff_le_add.mpr (peak_le (by positivity) fun i hi => ?_)) (by positivity)
  have h : q.read (tail s i) g ≤ q.trunc s g := le_peak (fun j => q.read (tail s j) g) hi
  exact (q.compare (tail s i) f g).trans ((add_le_add h (q.truncate_diff s f g i ht bound)).trans
    (by linarith))

end Shape

end QINilpotent.PaperI.Transfer
