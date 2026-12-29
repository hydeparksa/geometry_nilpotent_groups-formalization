module

public import QINilpotent.PaperII.FlagVolume.Descent

/-! The differential of a form descending modulo a subalgebra
vanishes on any tuple containing two vectors of the subalgebra. -/
@[expose] public section
namespace QINilpotent.PaperII.FlagVolume
open Module Filter Topology Set Metric Variation Adapted Forms Homology
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {K P Q : Submodule ℝ L} {x y z : L} {α : Form L n} {q : ℕ}

def Stable (e : ExpChart G L) (K : Submodule ℝ L) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, e.ad x y ∈ K

def Graded (H : Stratified e D i c) (K : Submodule ℝ L) : Prop :=
  ∀ j, ∀ x ∈ K, H.layer j x ∈ K

omit [FiniteDimensional ℝ L] in
theorem missed {α : Form L (n+1)} (h : Kills K α) (u : Fin (n+2) → L)
    {a b : Fin (n+1)} (le : a ≤ b) {l : Fin (n+2)} (m : u l ∈ K)
    (hj : l ≠ a.castSucc) (hk : l ≠ b.succ) :
    α (Matrix.vecCons z (b.removeNth (a.castSucc.removeNth u))) = 0 := by
  obtain ⟨r,rfl⟩ := Fin.exists_succAbove_eq hj
  have ne : r ≠ b := fun he => hk (he ▸ Fin.succAbove_castSucc_of_le a b le)
  obtain ⟨s,rfl⟩ := Fin.exists_succAbove_eq ne
  exact h _ s.succ (by simpa only [Matrix.cons_val_succ,Fin.removeNth] using m)

theorem Kills.contraction (H : Stratified e D i c) (h : Kills K α) (sub : Stable e K)
    (hz : z ∈ K) : Kills K ((ce e α).curryLeft z) := by
  cases n with
  | zero =>
    rw [ce_scalar H]
    intro v j
    exact j.elim0
  | succ n =>
    intro v l hl
    let u := Matrix.vecCons z v
    have hu : u 0 ∈ K := hz
    have hv : u l.succ ∈ K := hl
    change ce e α u = 0
    rw [ce_apply H,terms,neg_eq_zero]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b hb => ?_
    have le := Finset.mem_Ici.mp hb
    suffices α (Matrix.vecCons (e.ad (u a.castSucc) (u b.succ))
        (b.removeNth (a.castSucc.removeNth u))) = 0 by rw [this,smul_zero]
    by_cases ha : 0 = a.castSucc
    · by_cases eq : l.succ = b.succ
      · apply h _ 0
        rw [Matrix.cons_val_zero,← ha,← eq]
        exact sub _ hu _ hv
      exact missed h u le hv (by rw [← ha]; exact Fin.succ_ne_zero _) eq
    exact missed h u le hu ha (Fin.succ_ne_zero _).symm

end QINilpotent.PaperII.FlagVolume
