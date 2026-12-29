module

public import QINilpotent.PaperII.Euler.Rank

/-! A continuous action on a finite-dimensional vector space induces
a continuous action on its exterior algebra. -/
@[expose] public section
namespace QINilpotent.PaperII.Euler
open Module Filter Topology Set Metric Forms Homology MeasureTheory Measure
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {n : ℕ}
    {C : Type*} [Group C] [TopologicalSpace C]

structure LinearAction (C L : Type*) [Group C] [TopologicalSpace C]
    [NormedAddCommGroup L] [NormedSpace ℝ L] where
  act : C →* (L →L[ℝ] L)
  cont : Continuous act

namespace LinearAction

variable (A : LinearAction C L)

theorem coefficient (x : Chain L n) (f : Dual ℝ (Chain L n)) :
    Continuous (fun k => f (pushChain (A.act k) n x)) := by
  obtain ⟨α,hα⟩ := (Module.evalEquiv ℝ (Form L n)).surjective
    (f.comp LinearMap.toContinuousLinearMap.toLinearMap)
  have he : ∀ y : Chain L n, f y = y α := fun y =>
    (LinearMap.congr_fun hα y.toLinearMap).symm
  simp only [he,Homology.push_apply]
  have hc : Continuous (fun B : L →L[ℝ] L => α.compContinuousLinearMap B) :=
    (smooth_pull (contDiff_const (c := α)) contDiff_id).continuous
  exact x.continuous.comp (hc.comp A.cont)

noncomputable def chains (n : ℕ) : CompactAction C (Chain L n) where
  act := {
    toFun k := pushChain (A.act k) n
    map_one' := by
      rw [map_one]
      exact LinearMap.ext fun _ => rfl
    map_mul' k l := by
      rw [map_mul]
      exact LinearMap.ext fun _ => rfl }
  cont := A.coefficient

theorem trivial : (A.chains 0).fixed = ⊤ := by
  apply eq_top_iff.mpr
  intro x _ k
  apply ContinuousLinearMap.ext
  intro α
  change x (α.compContinuousLinearMap (A.act k)) = x α
  congr 1
  apply ContinuousAlternatingMap.ext
  intro v
  exact congrArg α (Subsingleton.elim _ _)

theorem rank_zero : finrank ℝ (A.chains 0).fixed = 1 := by
  rw [A.trivial]
  simpa using chain_finrank L 0

end LinearAction

end QINilpotent.PaperII.Euler
