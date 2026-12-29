module

public import QINilpotent.PaperI.ChoiceTuple.Pair

/-! A single choice of primitive on individual cuts agrees with the primitive on every common sequence. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace
open Mark

universe u
variable {G : Type*} [Group G] {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {M N : Space S} {x y : E}
variable [TopologicalSpace G] {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Y : L} {hS : S.Strong}
variable [IsTopologicalGroup G]
variable {W : Type*} [AddCommGroup W] [Module ℝ W]
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {F D : Space S → W}
variable {p q : Space S → Values U E}
variable [FiniteDimensional ℝ L] [FiniteDimensional ℝ U] {R : Coeff e U}
    {α : L →ₗ[ℝ] Values U E} (law : smoothLaw e) (h : R.rows.Closed S α)

noncomputable def primitive (M : Space S) : Values U E := by
  classical
  exact if hm : Admissible e M then (Rows.solve law hm h).exists.choose else 0

theorem solves (hm : Admissible e M) :
    ∀ f, R.rows.Solves M α (primitive law h M) f := by
  classical
  rw [primitive,dite_eq_left hm]
  exact (Rows.solve law hm h).exists.choose_spec

theorem compatibility : Projected e (primitive law h) := by
  intro M hm N le
  have hn := Exhaustion.subcut hm le
  apply Rows.unique law hn (solves law h hn)
  intro f
  refine ⟨N.mem _,fun a => ?_⟩
  have der := ((solves law h hm f).2 a).proj N
  rw [Rows.target_apply,map_add,Threshold.nested le] at der
  exact der

theorem agree {P : ℕ → Space S} (hP : Common e P) {u : ℕ → Values U E}
    (hu : ∀ j f, R.rows.Solves (P j) α (u j) f) (j : ℕ) :
    primitive law h (P j) = u j :=
  Rows.unique law (hP.cut j) (solves law h (hP.cut j)) (hu j)

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ U] in
theorem plain_compatible
    (solve : ∀ M : Space S, Admissible e M → ∃ z, Plain e M α z) :
    ∃ p : Space S → Values U E, Projected e p ∧ ∀ M : Space S, Admissible e M → Plain e M α (p M) := by
  classical
  let z (M : Space S) := if hm : Admissible e M then (solve M hm).choose else 0
  have hz (M : Space S) (hm : Admissible e M) : Plain e M α (z M) := by
    rw [show z M = _ from dite_eq_left hm]
    exact (solve M hm).choose_spec
  refine ⟨z,fun M hm N le => ?_,hz⟩
  have hn := Exhaustion.subcut hm le
  refine (hz N hn).unique ?_ hn
  intro f
  refine ⟨N.mem _,fun a => ?_⟩
  have d := ((hz M hm f).2 a).proj N
  rwa [Threshold.nested le] at d

end QINilpotent.PaperI.Choices
