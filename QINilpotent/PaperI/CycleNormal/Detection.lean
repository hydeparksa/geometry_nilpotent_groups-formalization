module

public import QINilpotent.PaperI.CycleNormal.Wedge

/-! It is enough to test cycle convergence on any family separating the third term. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

variable {G L H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}

noncomputable def nullRows (e : ExpChart G L) (ω : ℕ → L → L → H) :
    Submodule ℝ (Dual ℝ H) where
  carrier := { f | ∀ z, boundary e z = 0 → Tendsto (fun j => f (read (ω j) z)) atTop (𝓝 0) }
  zero_mem' := fun _ _ => tendsto_const_nhds
  add_mem' := by
    intro f g hf hg z hz
    simpa only [LinearMap.add_apply,zero_add] using (hf z hz).add (hg z hz)
  smul_mem' := by
    intro t f hf z hz
    simpa only [LinearMap.smul_apply,smul_eq_mul,mul_zero] using (hf z hz).const_mul t

theorem vanishes_by_detection [FiniteDimensional ℝ H] {ω : ℕ → L → L → H}
    (mem : ∀ j a b, ω j a b ∈ third N)
    (test : ∀ x ∈ third N, x ≠ 0 → ∃ f ∈ nullRows e ω, f x ≠ 0) : Vanishes e ω := by
  let R := nullRows e ω
  have le : (third N).toSubmodule.dualAnnihilator ≤ R := by
    intro f hf z _
    have he (j : ℕ) : f (read (ω j) z) = 0 := (Submodule.mem_dualAnnihilator _).mp hf _
      (read_mem (mem j) z)
    simp_rw [he]
    exact tendsto_const_nhds
  have hi : R.dualCoannihilator ≤ (third N).toSubmodule := by
    simpa only [Subspace.dualAnnihilator_dualCoannihilator_eq] using Submodule.dualCoannihilator_anti le
  have he : R.dualCoannihilator = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => (Submodule.mem_bot ℝ).mpr ?_
    by_contra hn
    obtain ⟨f,hf,hne⟩ := test x (hi hx) hn
    exact hne ((Submodule.mem_dualCoannihilator _).mp hx f hf)
  have ht : R = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := R),Submodule.dualAnnihilator_eq_top_iff]
    exact he
  intro z hz f
  have hf : f ∈ R := ht.symm ▸ Submodule.mem_top
  exact hf z hz

end QINilpotent.PaperI.Mark
