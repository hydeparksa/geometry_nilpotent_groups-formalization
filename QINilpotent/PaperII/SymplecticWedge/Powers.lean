module

public import QINilpotent.PaperII.SymplecticWedge.Cube

/-! A common construction of the four-chain and the horizontal volume. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open scoped Submodule

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {m n s : ℕ} {u v w y z : L} {M N : Submodule ℝ L}
    {C : Chain L n} {p : Fin n → L} {A : L →L[ℝ] L}
    {x a b c d : L} {r t : ℝ} {w₀ : Fin 6 → L}
namespace Bivector

def order : Fin 6 → Fin 6 := ![0,5,1,4,2,3]

theorem injective : Function.Injective order := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

noncomputable def four (p : Fin 6 → L) : Chain L 4 :=
  act p (act p (simple ![]))

noncomputable def six (p : Fin 6 → L) : Chain L 6 :=
  act p (four p)

theorem volume (p : Fin 6 → L) :
    six p = (-6:ℝ) • simple (p ∘ order) := by
  have t : p ∘ order = ![p 0,p 5,p 1,p 4,p 2,p 3] := by
    funext j
    fin_cases j <;> rfl
  rw [t,six,four,cube]
  rfl

theorem six_ne (h : LinearIndependent ℝ w₀) : six w₀ ≠ 0 := by
  rw [volume]
  exact smul_ne_zero (by norm_num) (simple_ne (h.comp order injective))

theorem four_ne (h : LinearIndependent ℝ w₀) : four w₀ ≠ 0 :=
  fun l => six_ne h (by rw [six,l,act_zero])

theorem four_mem (h : ∀ j, w₀ j ∈ M) : four w₀ ∈ part M 4 :=
  supported h (supported h (by rw [part_zero]; trivial))

theorem Carries.four_action (h : Carries A w₀ r) :
    pushChain A _ (four w₀) = (r^2) • four w₀ := by
  have t : pushChain A _ (simple (![] : Fin 0 → L)) = simple ![] := by
    rw [Euler.push_simple,show A ∘ (![] : Fin 0 → L) = ![] from funext (fun j => j.elim0)]
  rw [four,push,push,t,h _,h _,scalar,smul_smul,pow_two]

theorem Carries.six_action (h : Carries A w₀ r) :
    pushChain A _ (six w₀) = (r^3) • six w₀ := by
  rw [six,push,h.four_action,h _,scalar,smul_smul,pow_succ' r 2]

end Bivector

end QINilpotent.PaperII.Higher
