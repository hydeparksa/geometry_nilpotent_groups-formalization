module

public import QINilpotent.PaperI.CutPrimitive.Common
public import QINilpotent.Common.Congruence
public import QINilpotent.Common.InverseDexp

/-! The filtration in exponential coordinates gives nilpotence of the group. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology
open scoped RealInnerProductSpace ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ}

open Subgroup
open scoped commutatorElement

variable (C : CentralFiltration e c)

omit [FiniteDimensional ℝ L] in
theorem stage_ideal (n : ℕ) : e.ideal (C.stage n) :=
  fun x _ hy => C.nested (Nat.le_succ n) (C.lower x hy)

theorem ad_lower {n : ℕ} {x : L} (hx : x ∈ C.stage n) (g : G) :
    e.Ad g x - x ∈ C.stage (n+1) := by
  obtain ⟨y,rfl⟩ := e.exp.surjective g
  have hd := derivative_mem_submodule (ExpChart.Ad_deriv C.smooth y x)
    (fun s => C.lower y (C.Ad_stable (fun a ha => stage_ideal C n y ha) hx s)) 1
  rwa [one_smul,zero_smul,e.zero,e.Ad_one] at hd

theorem comm_lower {n : ℕ} {g : G} (hg : e.exp.symm g ∈ C.stage n) (h : G) :
    e.exp.symm ⁅g,h⁆ ∈ C.stage (n+1) := by
  obtain ⟨x,rfl⟩ := e.exp.surjective g
  rw [e.exp.symm_apply_apply] at hg
  have hd := C.product_congr (stage_ideal C (n+1)) (show x-x ∈ _ by simp)
    (ad_lower C ((C.stage n).neg_mem hg) h)
  simpa [ExpChart.product,e.exp_Ad,e.neg,commutatorElement_def,mul_assoc,
    show e.exp.symm 1 = 0 from e.exp.symm_apply_eq.mpr e.zero.symm] using hd

include C in
theorem nilpotent : Group.IsNilpotent G := by
  have h (n : ℕ) : ∀ i, c ≤ i+n → ∀ g, e.exp.symm g ∈ C.stage i →
      g ∈ upperCentralSeries G n := by
    induction n with
    | zero =>
      intro i hi g hg
      have hh := C.nested (show c ≤ i from hi) hg
      rw [C.stop,Submodule.mem_bot] at hh
      rw [← e.exp.apply_symm_apply g,hh,e.zero]
      exact Subgroup.one_mem _
    | succ n ih =>
      intro i hi g hg
      exact mem_upperCentralSeries_succ_iff.mpr fun y =>
        ih (i+1) (by omega) _ (comm_lower C hg y)
  exact ⟨c,eq_top_iff.mpr fun g _ => h c 0 (by omega) g (by rw [C.start]; exact Submodule.mem_top)⟩

end QINilpotent.PaperI.Cuts
