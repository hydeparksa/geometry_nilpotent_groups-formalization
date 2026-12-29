module

public import QINilpotent.PaperII.SerreRoots.Descent

/-! Paper II §13, split:root. Positive-norm roots, multiplicity one and the bound on every occurring degree. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra
open scoped RealInnerProductSpace

variable {K ι V : Type*} [Field K] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DecidableEq ι] [Fintype ι] {o i j : ι} {d e : ι → ℤ} {A : Datum ι}
namespace Realisation
variable (R : Realisation V A o)

theorem real_of_positive [CharZero K] {d : ι → ℤ} (h : slice K A d ≠ ⊥) (p : 0 < R.sq d) :
    RealDegree A d := by
  obtain ⟨i,u⟩ := R.descent (piece_nonneg h) p
  by_cases n : d = unit i
  · rw [n]
    exact .simple i
  have t := occurs_reflect h n
  have r := real_of_positive t (by rwa [R.sq_reflect])
  simpa only [reflect_twice] using r.step i
termination_by (height d).toNat
decreasing_by
  rw [height_reflect]
  have := height_pos h
  omega

theorem length_in_orbit (h : RealDegree A d) : ∃ i, R.sq d = R.length i := by
  induction h with
  | simple i => exact ⟨i,R.sq_unit _⟩
  | step i _ ih => rw [R.sq_reflect]; exact ih

theorem criterion (K : Type*) [Field K] [CharZero K] (p : 0 ≤ d) :
    slice K A d ≠ ⊥ ∧ 0 < R.sq d ↔ RealDegree A d := by
  refine ⟨fun h => R.real_of_positive h.1 h.2,fun h => ⟨h.occurs K p,?_⟩⟩
  obtain ⟨i,t⟩ := R.length_in_orbit h
  rw [t]
  exact R.positive i

theorem multiplicity [CharZero K] (h : slice K A d ≠ ⊥) (p : 0 < R.sq d) :
    finrank K (slice K A d) = 1 :=
  (R.real_of_positive h p).dimension K (piece_nonneg h)

noncomputable def longest := (Finset.univ.image R.length).max'
  ⟨R.length o,Finset.mem_image_of_mem R.length (Finset.mem_univ o)⟩

theorem length_le (i : ι) : R.length i ≤ R.longest :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem R.length (Finset.mem_univ i))

theorem bound [CharZero K] (h : slice K A d ≠ ⊥) :
    ‖R.weight d‖ ^ 2 + R.cost * (d o : ℝ)^2 ≤ R.longest := by
  change R.sq d ≤ _
  rcases le_or_gt (R.sq d) 0 with k|k
  · exact k.trans ((R.positive o).le.trans (R.length_le _))
  obtain ⟨i,t⟩ := R.length_in_orbit (R.real_of_positive h k)
  exact t.le.trans (R.length_le _)

end Realisation

end QINilpotent.PaperII.Serre
