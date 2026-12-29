module

public import QINilpotent.PaperI.LoopLength.Transfer
public import QINilpotent.PaperI.ForwardConjugation.Source

/-! Lift each conjugation term to its exact homogeneous degree on an auxiliary free group. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {n : ℕ} (C : CentralFiltration e n)
    {N : Submodule ℝ L} {J : Subgroup G} (m : e.matches J N)
    {c : ℕ} (F : Geometry.Free.Model N c) (le : n ≤ c)
variable {X Y : L} {Z : F.L} {a b d : ℝ} (hX : X ∈ N)
    (hz : Z ∈ stratum F.e F.i 1) (hy : F.linear C le N.subtype Z = Y)

include hz in
omit [FiniteDimensional ℝ L] in
theorem term_degree (x : N) (j : ℕ) :
    sourceTerm F.e (F.i x) Z j ∈ stratum F.e F.i (j+1) := by
  apply Submodule.smul_mem
  induction j with
  | zero => rw [pow_zero]; exact hz
  | succ j ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact mem_next_stratum x ih

include hy in
theorem term_map (x : N) (j : ℕ) :
    F.linear C le N.subtype (sourceTerm F.e (F.i x) Z j) =
      sourceTerm e x.val Y j := by
  rw [sourceTerm,sourceTerm,map_smul]
  congr 1
  induction j with
  | zero => rw [pow_zero,pow_zero]; exact hy
  | succ j ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,F.linear_ad,F.linear_lift,ih]
    rfl

def Relative (e : ExpChart G L) (X Y : L) (b d : ℝ) :=
  ∀ j : ℕ, sourceTerm e X Y j ≠ 0 → (j:ℝ) + b ≤ d * ((j:ℝ) + 2)

include C in
omit [FiniteDimensional ℝ L] in
theorem relative_class (hb : b ≤ 2) :
    Relative e X Y b (1 - (2-b)/((n:ℝ)+2)) := by
  intro j hj
  have hn : j < n := by
    by_contra! h
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
    apply hj
    rw [sourceTerm,add_comm,pow_add,mul_apply_eq_comp,C.ad_power_zero,map_zero,smul_zero]
  have h : (j:ℝ) < n := by exact_mod_cast hn
  have h' := mul_le_mul_of_nonneg_left (show (j:ℝ)+2 ≤ (n:ℝ)+2 by linarith)
    (sub_nonneg.mpr hb)
  field_simp
  nlinarith

omit [FiniteDimensional ℝ L] in
theorem relative_commute (h : e.ad X Y = 0) : Relative e X Y b (b/2) := by
  intro j hj
  cases j with
  | zero => simp only [Nat.cast_zero]; linarith
  | succ j =>
    exfalso
    apply hj
    rw [sourceTerm,pow_succ,mul_apply_eq_comp,h,map_zero,smul_zero]

end QINilpotent.PaperI.Loops
