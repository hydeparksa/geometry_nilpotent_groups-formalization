module

public import QINilpotent.PaperI.SmoothOrbit.Pairing

/-! Recover the strong fourth-moment graph by integrating the translated weak identities. -/
@[expose] public section
namespace QINilpotent.PaperI.Window
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {S : Action G (Hilbert μ)} {R : FourthAction S}
    {a : L} {u v : Fourth μ}

variable [FiniteDimensional ℝ L] (hS : S.Strong) (law : smoothLaw e)

include hS law

theorem Pairing.primitive (R : FourthAction S) (h : Pairing S e a u v) (t : ℝ) :
    R.T (e.exp (t • a)) u - u = ∫ s : ℝ in 0..t, R.T (e.exp (s • a)) v := by
  apply embed_injective
  apply Action.separate hS law
  intro y hy
  let ℓ := (innerSL ℝ y).comp (embed (μ := μ))
  have hc : Continuous fun s : ℝ => R.T (e.exp (s • a)) v :=
    (R.strong v).comp (e.exp.continuous.comp (continuous_id.smul continuous_const))
  have hd (s : ℝ) : HasDerivAt (fun t : ℝ => ⟪S.T (e.exp (t • a)) (embed u),y⟫)
      (ℓ (R.T (e.exp (s • a)) v)) s := by
    change HasDerivAt _ ⟪y,embed (R.T _ v)⟫ _
    rw [real_inner_comm,← R.lift]
    exact h.line law hy s
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((ℓ.continuous.comp hc).intervalIntegrable 0 t)
  rw [ℓ.intervalIntegral_comp_comm (hc.intervalIntegrable _ _),zero_smul,e.zero,S.one,R.lift] at he
  rw [map_sub,inner_sub_left,real_inner_comm y (embed (∫ s : ℝ in 0..t, R.T (e.exp (s • a)) v))]
  exact he.symm

theorem Pairing.strong (R : FourthAction S) (h : Pairing S e a u v) : R.HasD e a u v := by
  have hc : Continuous fun s : ℝ => R.T (e.exp (s • a)) v :=
    (R.strong v).comp (e.exp.continuous.comp (continuous_id.smul continuous_const))
  have hh := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (0:ℝ) 0)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have eq (s : ℝ) : R.T (e.exp (s • a)) u =
      (∫ t : ℝ in 0..s, R.T (e.exp (t • a)) v) + u :=
    sub_eq_iff_eq_add.mp (h.primitive hS law R s)
  unfold FourthAction.HasD
  simp_rw [eq]
  simpa only [zero_smul,e.zero,map_one] using! hh.add_const u

end QINilpotent.PaperI.Window
