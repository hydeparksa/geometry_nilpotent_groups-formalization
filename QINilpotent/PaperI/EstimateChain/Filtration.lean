module

public import QINilpotent.PaperI.EstimateChain.Basic

/-! Adjoin one operator Z normalising the old generators A. Moving an old
generator past the leading power of Z introduces only lower powers.
No uniqueness of the leading coefficient is needed. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module Set PaperII


open PaperII.FiniteType

namespace Chain

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
    {A B : Set (End ℂ M)} {Z T : End ℂ M} {P U V : Submodule ℂ M}
    {s : Set M} {x : M} {n : ℕ}

def Normalises (A : Set (End ℂ M)) (Z : End ℂ M) : Prop :=
  ∀ T ∈ A, T*Z - Z*T ∈ Submodule.span ℂ A

/-- Powers strictly below n, with coefficients in the old module P. -/
noncomputable def lower (Z : End ℂ M) (P : Submodule ℂ M) : ℕ → Submodule ℂ M
  | 0 => ⊥
  | n+1 => lower Z P n ⊔ P.map (Z^n)

theorem lower_mono (Z : End ℂ M) (P : Submodule ℂ M) : Monotone (lower Z P) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [lower]
  exact le_sup_left

theorem power_mem (Z : End ℂ M) (n : ℕ) (h : x ∈ P) : (Z^n) x ∈ lower Z P (n+1) :=
  Submodule.mem_sup_right (Submodule.mem_map_of_mem h)

theorem lower_split (h : x ∈ lower Z P (n+1)) :
    ∃ y ∈ lower Z P n, ∃ t ∈ P, y + (Z^n) t = x := by
  obtain ⟨y,hy,z,hz,eq⟩ := Submodule.mem_sup.mp h
  obtain ⟨t,ht,rfl⟩ := Submodule.mem_map.mp hz
  exact ⟨y,hy,t,ht,eq⟩

theorem lower_step (h : x ∈ lower Z P n) : Z x ∈ lower Z P (n+1) := by
  induction n generalizing x with
  | zero =>
    rw [lower,Submodule.mem_bot] at h
    rw [h,map_zero]
    exact Submodule.zero_mem _
  | succ n ih =>
    obtain ⟨y,hy,t,ht,rfl⟩ := lower_split h
    rw [map_add,← mul_apply_eq_comp,← pow_succ']
    exact Submodule.add_mem _ (lower_mono Z P (Nat.le_succ _) (ih hy)) (power_mem Z _ ht)

theorem lower_invariant (hZ : Normalises A Z) (hP : Invariant A P) (n : ℕ) :
    Invariant A (lower Z P n) ∧
    ∀ T ∈ A, ∀ t ∈ P, T ((Z^n) t) - (Z^n) (T t) ∈ lower Z P n := by
  induction n with
  | zero =>
    simp only [lower,pow_zero,one_apply_eq_self,sub_self,Submodule.zero_mem,implies_true,and_true]
    intro T _ x hx
    rw [Submodule.mem_bot] at hx
    rw [hx,map_zero]
    exact Submodule.zero_mem _
  | succ n ih =>
    have inv : Invariant A (lower Z P (n+1)) := by
      intro T hT x hx
      obtain ⟨y,hy,t,ht,rfl⟩ := lower_split hx
      have low := (lower Z P n).add_mem (ih.1 T hT _ hy) (ih.2 T hT t ht)
      have inc := lower_mono Z P (Nat.le_succ n) low
      have high := power_mem Z n (hP T hT _ ht)
      rw [map_add]
      simpa only [add_assoc,sub_add_cancel] using (lower Z P (n+1)).add_mem inc high
    refine ⟨inv,fun T hT t ht => ?_⟩
    have a := inv.span (hZ T hT) (power_mem Z n ht)
    have b := lower_step (ih.2 T hT t ht)
    rw [LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp] at a
    rw [map_sub] at b
    rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
    simpa only [sub_add_sub_cancel] using (lower Z P (n+1)).add_mem a b

theorem hull_covered (hZ : Normalises A Z) (s : Set M) (h : x ∈ hull (insert Z A) s) :
    ∃ n, x ∈ lower Z (hull A s) n := by
  let P := hull A s
  have eq {y} : y ∈ ⨆ n, lower Z P n ↔ ∃ n, y ∈ lower Z P n :=
    Submodule.mem_iSup_of_directed _ (lower_mono Z P).directed_le
  have inv : Invariant (insert Z A) (⨆ n, lower Z P n) := by
    intro T hT y hy
    obtain ⟨j,hj⟩ := eq.mp hy
    rcases hT with rfl|hT
    · exact eq.mpr ⟨_,lower_step hj⟩
    · exact eq.mpr ⟨j,(lower_invariant hZ (hull_invariant A s) j).1 T hT _ hj⟩
  have incl : s ⊆ (⨆ n, lower Z P n : Submodule ℂ M) := by
    intro y hy
    apply eq.mpr
    refine ⟨1,?_⟩
    simpa only [pow_zero,one_apply_eq_self] using power_mem Z 0 (mem_hull A hy)
  exact eq.mp (hull_le inv incl h)

end Chain

end QINilpotent.PaperI.Estimates
