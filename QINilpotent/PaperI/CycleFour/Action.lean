module

public import QINilpotent.PaperI.CycleFour.Dense

/-! The fourth-moment action and the product rule in the second-moment graph. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {S : Action G (Hilbert μ)}

structure FourthAction (S : Action G (Hilbert μ)) where
  T : G →* (Fourth μ →L[ℝ] Fourth μ)
  strong : ∀ x, Continuous (fun g => T g x)
  lift : ∀ g u, S.T g (embed u) = embed (T g u)
  prod : ∀ g u v, S.T g (times u v) = times (T g u) (T g v)

namespace FourthAction
variable {R : FourthAction S} {x y z w : Fourth μ} {a : L}

def HasD (R : FourthAction S) (e : ExpChart G L) (a : L) (x y : Fourth μ) :=
  HasDerivAt (fun t : ℝ => R.T (e.exp (t • a)) x) y 0

def Graph (R : FourthAction S) (e : ExpChart G L) (x : Fourth μ) (d : L →ₗ[ℝ] Fourth μ) :=
  ∀ a, R.HasD e a x (d a)

omit [IsTopologicalGroup G] in
theorem HasD.lift (hx : R.HasD e a x y) : S.HasD e a (embed x) (embed y) := by
  unfold Action.HasD
  simp_rw [R.lift]
  exact embed.hasFDerivAt.comp_hasDerivAt _ hx

omit [IsTopologicalGroup G] in
theorem HasD.prod (hx : R.HasD e a x y) (hz : R.HasD e a z w) :
    S.HasD e a (times x z) (times y z + times x w) := by
  unfold Action.HasD
  simp_rw [R.prod]
  have hh := (times.hasFDerivAt.comp_hasDerivAt _ hx).clm_apply hz
  simpa only [zero_smul,e.zero,map_one,Function.comp_apply] using! hh

omit [IsTopologicalGroup G] in
theorem HasD.cube (hx : R.HasD e a x y) : ⟪times x x,embed y⟫ = 0 := by
  have hh := (hx.prod hx).skew hx.lift
  rw [times_comm y x,inner_add_left,times_swap x y x,times_comm y x,
    ← times_swap x x y] at hh
  linarith

end FourthAction

end QINilpotent.PaperI.Mark
