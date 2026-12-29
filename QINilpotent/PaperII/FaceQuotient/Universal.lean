module

public import QINilpotent.PaperII.NonzeroFace.Three

/-! The same closure rules apply to the universal positive presentation before taking the quotient. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A : Serre.Datum (Option ι)}
    {δ a b : Option ι → ℤ} {u v w : ι → ℤ} {o l : ι} {j k : ℤ}
    {σ : (Option ι → ℤ) → Prop}
    {r : List ι}
    {R : Finset (ι → ℤ)} {N : Finset ι}

open Serre

def upstairs (A : Datum (Option ι)) (a : Option ι → ℤ) :=
  0 < a none ∧ slice ℝ A a ≠ ⊥

theorem turn_above (h : upstairs A a) (o : ι) : upstairs A (reflect A (some o) a) := by
  refine ⟨by simpa [reflect,unit] using h.1,occurs_reflect h.2 ?_⟩
  intro t
  have v := h.1
  simp [t,unit] at v

theorem lower_above (h : upstairs A a) (t : mark A (some o) a < 0) :
    upstairs A (a + unit (some o)) := by
  obtain ⟨z,k,n⟩ := (Submodule.ne_bot_iff _).mp h.2
  exact ⟨by simpa [unit] using h.1,(Submodule.ne_bot_iff _).mpr
    ⟨_,raise_mem _ k,Placement.inject_generator k n h.1 t⟩⟩

theorem upper_above (h : upstairs A a) (t : 0 < mark A (some o) a) :
    upstairs A (a - unit (some o)) := by
  have e : mark A (some o) (reflect A (some o) a) < 0 := by
    rw [reflect,mark_line]; omega
  have l := turn_above (lower_above (turn_above h _) e) o
  have g : reflect A (some o) (reflect A (some o) a + unit (some o)) = a - unit (some o) := by
    rw [reflect,mark_add,mark_unit,Datum.entry,ite_eq_left rfl,reflect,mark_line]
    rw [add_assoc,add_assoc,← one_smul ℤ (unit (some o))]
    simp only [smul_smul,mul_one,← add_smul]
    module
  rwa [g] at l

theorem universal (A : Datum (Option ι)) : Support A (upstairs A) where
  positive _ h := h.1
  occurs _ h := h.2
  turn _ h := turn_above h
  down _ _ h t := lower_above h t
  up _ _ h t := upper_above h t
  lift _ _ _ h _ t _ r p := ⟨by simpa [t,unit] using h.1,r.occurs ℝ p⟩

end QINilpotent.PaperII.Higher
