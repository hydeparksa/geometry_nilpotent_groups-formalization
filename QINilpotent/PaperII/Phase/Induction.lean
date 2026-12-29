module

public import QINilpotent.PaperII.Phase.Defect

/-! Integration by parts is the induction step. Given a lower
coefficient h and a negative factor p, write the horizontal coordinate
as a sum of the two signs. For its negative part q take dk = p dq.
Then h dk = d(hk) − k dh, and the final term is covered by induction. -/
@[expose] public section
namespace QINilpotent.PaperII.Phase
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial
open QINilpotent.PaperII.Fibres Graph PlaneCR Complex
open scoped RealInnerProductSpace InnerProduct
open Plane
open scoped ComplexConjugate

variable {p q f g h : ℂ → ℂ} {s : Set ℂ} {x y : ℂ} {ι : Type*}

def Split (s : Set ℂ) (b : ℂ → ℂ) : Prop :=
  ∃ a q, Positive s a ∧ Negative s q ∧ b = fun x => a x + q x

theorem Good.term (b : Good s h) (d : Split s f) (a : Negative s p) :
    Realised s (fun x => p x * (h x * defect s f x)) := by
  obtain ⟨u,q,w,v,rfl⟩ := d
  obtain ⟨k,c,t⟩ := a.integrate v
  obtain ⟨l,m,e⟩ := b.2 _ c
  have j := b.tracked.mul c.tracked
  refine ⟨_,j.sub m,?_⟩
  filter_upwards [defect_sub s j.1 m.1,defect_add s w.1 v.1,defect_mul s b.1 c.1,w.2,t,e]
    with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁,h₂,h₃,h₄,h₅,h₆]
  ring

theorem step [Fintype ι] {u v : ι → ℂ → ℂ} (a : LocallyLipschitz f)
    (b : ∀ i, Good s (u i)) (d : ∀ i, Split s (v i))
    (e : ∀ᵐ x, defect s f x = ∑ i, u i x * defect s (v i) x) : Good s f := by
  refine ⟨a,fun p n => ?_⟩
  apply (realised_sum Finset.univ (fun i => (b i).term (d i) n)).congr
  filter_upwards [e] with x t
  rw [t,Finset.mul_sum]

theorem good_zero (s : Set ℂ) : Good s (fun _ => 0) := by
  refine ⟨(LipschitzWith.const _).locallyLipschitz,fun _ _ => ?_⟩
  apply (realised_zero s).congr
  filter_upwards with x
  simp [defect]

end QINilpotent.PaperII.Phase
