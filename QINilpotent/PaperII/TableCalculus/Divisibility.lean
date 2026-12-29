module

public import QINilpotent.PaperII.TableCalculus.Metric

/-! The coroot of a real multidegree has integral coordinates, including its extra coordinate. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Set LieAlgebra
open Serre

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A : Datum ι}
    {a b : ι → ℤ} {o l : ι} {r : ℤ}

namespace IntegralScale
variable (q : IntegralScale A)

theorem divides_mark (h : ∀ i, r ∣ q.size i * a i) (j : ι) :
    r ∣ q.size j * mark A j a := by
  rw [mark,Finset.mul_sum]
  apply Finset.dvd_sum
  intro i _
  rw [mul_left_comm,q.symmetric j i,mul_left_comm,← mul_assoc]
  exact dvd_mul_of_dvd_left (h i) _

theorem primitive (h : RealDegree A a) :
    ∃ i, q.norm a = 2 * q.size i ∧ ∀ j, q.size i ∣ q.size j * a j := by
  induction h with
  | simple i =>
    refine ⟨i,q.simple_eq i,fun j => ?_⟩
    by_cases b : j = i
    · subst j; exact dvd_mul_right _ _
    simp [unit,b]
  | @step a l _ ih =>
    obtain ⟨i,t,k⟩ := ih
    refine ⟨i,(q.reflect_eq _ _).trans t,fun j => ?_⟩
    rw [reflect,Pi.add_apply,Pi.smul_apply,mul_add]
    apply dvd_add (k j)
    by_cases b : j = l
    · subst j
      simpa [unit,zsmul_eq_mul] using q.divides_mark k l
    simp [unit,b]

theorem divisibility (h : slice ℝ A a ≠ ⊥) (p : 0 < q.norm a) (j : ι) :
    q.norm a ∣ 2 * (q.size j * a j) := by
  obtain ⟨i,e,u⟩ := q.primitive (q.positive_real h p)
  rw [e]
  exact mul_dvd_mul_left _ (u j)

end IntegralScale

end QINilpotent.PaperII.Higher
