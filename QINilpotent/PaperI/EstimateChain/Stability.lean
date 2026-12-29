module

public import QINilpotent.PaperI.EstimateChain.Leading

/-! The diagonal chain of leading coefficients stabilises. Only finitely
many lower degrees remain, and each stabilises separately. This proves
the ascending chain condition upon adjoining the normalising operator. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module Set PaperII


open PaperII.FiniteType

namespace Chain

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
    {A B : Set (End ℂ M)} {Z T : End ℂ M} {P U V : Submodule ℂ M}
    {s : Set M} {x : M} {n : ℕ}

theorem Acc.leading (acc : Acc A) (hZ : Normalises A Z) (hs : s.Finite)
    {W : ℕ → Submodule ℂ M} (mono : Monotone W)
    (inv : ∀ k, Invariant (insert Z A) (W k)) :
    ∃ k, ∀ l ≥ k, ∀ j, lead Z (hull A s) j (W l) ≤ lead Z (hull A s) j (W k) := by
  let P := hull A s
  let F (j k : ℕ) := lead Z P j (W k)
  have old := hull_invariant A s
  have sub (j k : ℕ) : F j k ≤ hull A s := inf_le_left
  have gen (j k : ℕ) : Invariant A (F j k) := lead_invariant hZ old (inv k).old j
  have first (k) : Monotone (fun j => F j k) := lead_increasing P (inv k)
  have second (j) : Monotone (F j) := (lead_mono Z P j).comp mono
  have increasing {i j k l} (h : i ≤ j) (g : k ≤ l) : F i k ≤ F j l :=
    ((first k) h).trans ((second j) g)
  obtain ⟨d,hd⟩ := acc s hs (fun j => F j j) (fun _ _ h => increasing h h)
    (fun j => sub j j) (fun j => gen j j)
  choose cutoff bound using fun j => acc s hs (F j) (second j) (sub j) (gen j)
  let k := max d ((Finset.range d).sup cutoff)
  have dk : d ≤ k := le_max_left _ _
  refine ⟨k,fun l hl j => ?_⟩
  rcases le_or_gt d j with hj|hj
  · have jmax := le_max_left j l
    exact (increasing jmax (le_max_right j l)).trans
      ((hd _ (hj.trans jmax)).trans (increasing hj dk))
  · have c : cutoff j ≤ k := (Finset.le_sup (f := cutoff) (Finset.mem_range.mpr hj)).trans
      (le_max_right _ _)
    exact (bound j l (c.trans hl)).trans (second j c)

theorem Acc.insert (acc : Acc A) (hZ : Normalises A Z) : Acc (insert Z A) := by
  intro s hs W mono sub inv
  obtain ⟨k,hk⟩ := acc.leading hZ hs mono inv
  refine ⟨k,fun l hl x hx => ?_⟩
  obtain ⟨n,hn⟩ := hull_covered hZ s (sub l hx)
  exact equal_on_lower (mono hl) (hk l hl) hn hx

/-- Adjoin a finite layer whose commutators with the old and new
operators all belong to the old span. -/
theorem Acc.layer (acc : Acc A) (fin : B.Finite)
    (normal : ∀ Z ∈ B, ∀ T ∈ B ∪ A, T*Z - Z*T ∈ Submodule.span ℂ A) :
    Acc (B ∪ A) := by
  induction B,fin using Set.Finite.induction_on with
  | empty => rw [empty_union]; exact acc
  | @insert Z B _ _ ih =>
    rw [insert_union]
    have old := ih (fun S hs T ht => normal S (mem_insert_of_mem _ hs) T
      (union_subset_union_left _ (subset_insert _ _) ht))
    apply old.insert
    intro T ht
    exact Submodule.span_mono (subset_union_right : A ⊆ B ∪ A)
      (normal Z (mem_insert _ _) T (union_subset_union_left _ (subset_insert _ _) ht))

theorem Acc.dependence (acc : Acc A) (gen : ∃ s : Set M, s.Finite ∧ hull A s = ⊤)
    (T : End ℂ M) (x : M) :
    ∃ m : ℕ, 0 < m ∧ (T^m) x ∈ hull A {z | ∃ j < m, (T^j) x = z} := by
  obtain ⟨s,hs,eq⟩ := gen
  let seed (k : ℕ) := {z | ∃ j ≤ k, (T^j) x = z}
  let W (k) := hull A (seed k)
  have mono : Monotone W := by
    intro k l h
    apply hull_mono
    rintro _ ⟨j,hj,rfl⟩
    exact ⟨j,hj.trans h,rfl⟩
  obtain ⟨k,hk⟩ := acc s hs W mono (fun j => by rw [eq]; exact le_top)
    (fun j => hull_invariant _ _)
  refine ⟨k+1,Nat.succ_pos _,?_⟩
  have h : (T^(k+1)) x ∈ W k := hk _ (Nat.le_succ k) (mem_hull A ⟨k+1,le_rfl,rfl⟩)
  simpa only [Nat.lt_succ_iff] using! h

end Chain

end QINilpotent.PaperI.Estimates
