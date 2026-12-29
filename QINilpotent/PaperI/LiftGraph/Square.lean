module

public import QINilpotent.PaperI.LiftGraph.Covariant

/-! The square of the covariant derivative in the first derivative graph. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} {c : ℕ} (C : CentralFiltration e c)
variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    (A : L →ₗ[ℝ] H) {p : Values H E} {d : L →ₗ[ℝ] Values H E}

theorem ad_defect (x y z : H) (p : Values H E) :
    push (bracket H (z - ⁅x,y⁆)) p =
      push (bracket H z) p - push (bracket H x) (push (bracket H y) p) +
        push (bracket H y) (push (bracket H x) p) := by
  induction p using Mark.induction with
  | zero => simp
  | add p q hp hq => simp only [map_add,hp,hq]; abel
  | pure v t =>
    simp only [push_simple,bracket_apply,sub_lie,lie_lie]
    apply LinearMap.ext
    intro f
    simp only [LinearMap.add_apply,LinearMap.sub_apply,simple_apply,map_sub,sub_smul]
    abel

theorem cov_defect (a b : L) :
    twistDefect (e := e) A (cov A p d) a b -
        push (bracket H (A (e.ad a b) - ⁅A a,A b⁆)) p = twistDefect (e := e) A d a b := by
  rw [ad_defect]
  simp only [twistDefect,cov_apply,map_add]
  abel

variable [FiniteDimensional ℝ L]
include C in
theorem Derivative.square (hp : Derivative S e p d) (a b : L) :
    Equation S e A (cov A p d) a b (push (bracket H (A (e.ad a b) - ⁅A a,A b⁆)) p) := by
  intro f u hu
  rw [← LinearMap.sub_apply,cov_defect]
  have hg : S.Graph e (p f) (d.flip f) := fun x => hp x f
  have hh := d_closed C hg a b u hu
  have ha := (hp b (f.comp (bracket H (A a)))).skew (hu.hasD C.smooth b)
  have hb := (hp a (f.comp (bracket H (A b)))).skew (hu.hasD C.smooth a)
  simp only [cov_apply,twistDefect,LinearMap.add_apply,LinearMap.sub_apply,push_apply,
    inner_add_left,inner_sub_left,LinearMap.flip_apply] at hh ⊢
  linarith

end QINilpotent.PaperI.Mark
