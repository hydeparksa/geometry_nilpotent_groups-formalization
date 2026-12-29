module

public import QINilpotent.PaperI.TransportPositive.Separation
public import QINilpotent.PaperI.TransportForms.Section

/-! The alternative for the passive forms. Repeated generators are allowed in the trace condition, so no change of basis is required for a sum of squares. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
variable {L : Type*} {ρ : L → Module.End ℝ U}

theorem alternative (T : Triple U ℝ) [FiniteDimensional ℝ U] :
    (∃ d, Definite T d) ∨ ∃ (ι : Type) (_ : Fintype ι) (v : ι → U),
      Traces.Condition T v ∧ (∃ j, v j ∉ radical T) := by
  obtain ⟨P⟩ := representatives T
  let e := (Module.finBasis ℝ (Dual ℝ T.first)).equivFun
  let b := ((T.T.comp P.s).compl₂ P.s).compr₂ T.first.subtype.dualMap
  let B := b.compr₂ e.toLinearMap
  have rule (x : Model T) (s : T.first) : b x x s = T.T (P.s x) (P.s x) s.val := rfl
  rcases separate B with ⟨d,h⟩ | ⟨ι,inst,u,⟨j,hj⟩,eq⟩
  · left
    obtain ⟨s,hs⟩ := (Module.evalEquiv ℝ T.first).surjective (d.comp e.toLinearMap)
    refine ⟨s,s.property,fun x hx => ?_⟩
    rw [P.passive s.property,← rule]
    change 0 < (Module.evalEquiv ℝ T.first s) (b (P.p x) (P.p x))
    rw [hs]
    exact h _ (mt (P.zero _).mp hx)
  right
  refine ⟨ι,inst,fun i => P.s (u i),?_,j,P.survives hj⟩
  intro s hs
  have z : ∑ i, b (u i) (u i) = 0 := by
    apply e.injective
    rw [_root_.map_sum,map_zero]
    exact eq
  have z' := LinearMap.congr_fun z ⟨s,hs⟩
  rw [LinearMap.sum_apply,LinearMap.zero_apply] at z'
  simpa only [T.skew _ s,Finset.sum_neg_distrib,neg_eq_zero] using
    (show ∑ i, T.T (P.s (u i)) (P.s (u i)) s = 0 from z')

theorem Compatible.alternative [FiniteDimensional ℝ U] (h : Compatible T ρ) :
    (∃ d, Definite T d) ∨ ∃ (ι : Type) (_ : Fintype ι) (v : ι → U),
      Traces.Condition T v ∧ (∃ j, v j ∉ radical T) ∧ ∀ a j, ρ a (v j) ∈ radical T := by
  rcases Transport.alternative T with p|⟨ι,inst,v,hv,nz⟩
  · exact .inl p
  exact .inr ⟨ι,inst,h.fixed_relation hv nz⟩

end QINilpotent.PaperI.Transport
