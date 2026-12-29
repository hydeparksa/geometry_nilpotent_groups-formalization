module

public import QINilpotent.PaperII.SerreRoots.Criterion

/-! The symmetrised Cartan form in root coordinates. Lengths are recorded by half their squares. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra
open scoped BigOperators

variable {K ι : Type*} [Field K] [DecidableEq ι] [Fintype ι] {A : Datum ι}
    {d e : ι → ℤ} {o i j : ι} {r b : ℝ} {u v w : ι → ℝ}

structure Symmetriser (A : Datum ι) [DecidableEq ι] where
  scale : ι → ℝ
  pos : ∀ i, 0 < scale i
  symm : ∀ i j, scale i * (A.entry i j : ℝ) = scale j * (A.entry j i : ℝ)

namespace Symmetriser
variable (s : Symmetriser A)

noncomputable def row (A : Datum ι) (u : ι → ℝ) (i : ι) :=
  ∑ j, (A.entry i j : ℝ) * u j

noncomputable def form (u v : ι → ℝ) := ∑ i, u i * (s.scale i * row A v i)

noncomputable def sq (d : ι → ℤ) := s.form (fun i => (d i : ℝ)) (fun i => (d i : ℝ))

theorem integral_row (d : ι → ℤ) (i : ι) :
    row A (fun j => (d j : ℝ)) i = (mark A i d : ℝ) := by
  simp [row,mark,mul_comm]

theorem expand (d : ι → ℤ) : s.sq d = ∑ i, (d i : ℝ) * (s.scale i * (mark A i d : ℝ)) := by
  simp only [sq,form,integral_row]

theorem row_add (A : Datum ι) (u v : ι → ℝ) (i : ι) :
    row A (u+v) i = row A u i + row A v i := by
  simp [row,mul_add,Finset.sum_add_distrib]

theorem form_symm (u v : ι → ℝ) : s.form u v = s.form v u := by
  simp only [form,row,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc (s.scale j),s.symm]
  ring

theorem form_add (u v w : ι → ℝ) : s.form (u+v) w = s.form u w + s.form v w := by
  simp [form,add_mul,Finset.sum_add_distrib]

theorem form_smul (t : ℝ) (u v : ι → ℝ) : s.form (t • u) v = t * s.form u v := by
  simp [form,Finset.mul_sum,mul_assoc]

theorem form_unit (i : ι) (v : ι → ℝ) :
    s.form (fun j => (unit i j : ℝ)) v = s.scale i * row A v i := by
  simp [form,ite_mul]

theorem sq_unit (i : ι) : s.sq (unit i) = 2*s.scale i := by
  rw [sq,s.form_unit,integral_row,mark_unit,Datum.entry,ite_eq_left rfl]
  push_cast
  ring

end Symmetriser

end QINilpotent.PaperII.Serre
