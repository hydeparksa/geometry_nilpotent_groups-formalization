module

public import QINilpotent.PaperI.SmoothOrbit.Centred

/-! Differentiate a translated increment against a smooth vector, using the inverse action on the test. -/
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
variable {α : L →ₗ[ℝ] Fourth μ}
variable [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
    (hS : S.Strong) (h : Scalar.Closed S e (lower α))

noncomputable def velocity (S : Action G (Hilbert μ)) (e : ExpChart G L)
    (α : L →ₗ[ℝ] Fourth μ) (y : Hilbert μ) (u : Fourth μ) : L →ₗ[ℝ] ℝ :=
  (innerSL ℝ y).toLinearMap.comp (lower α) -
    (innerSL ℝ (embed u)).toLinearMap.comp
      (gradient e (fun g => S.T g y) 1).toLinearMap

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem evaluate (a : L) (y : Hilbert μ) (u : Fourth μ) :
    velocity S e α y u a = ⟪embed (α a),y⟫ - ⟪embed u,S.D e a y⟫ := by
  change ⟪y,embed (α a)⟫ - _ = _
  rw [real_inner_comm]
  rfl

omit [IsTopologicalGroup G] in
theorem velocity_cont {X : Type*} [TopologicalSpace X] {z : X → L} {w : X → Fourth μ}
    (y : Hilbert μ) (hz : Continuous z) (hw : Continuous w) :
    Continuous (fun t => velocity S e α y (w t) (z t)) := by
  simp only [evaluate]
  exact ((embed.continuous.comp (α.continuous_of_finiteDimensional.comp hz)).inner
    continuous_const).sub ((embed.continuous.comp hw).inner
      ((gradient e (fun g => S.T g y) 1).continuous.comp hz))

include C hS h in
theorem directional (R : FourthAction S) (a : L) (g : G) {y : Hilbert μ}
    (hy : S.Smooth e y) :
    HasDerivAt (fun t : ℝ => ⟪embed (increment R e α (e.exp (t • a) * g)),y⟫)
      (velocity S e α y (increment R e α g) a) 0 := by
  have hh := (Scalar.derivative (α := lower α) (e := e) hS a).inner ℝ
    (hasDerivAt_const (0:ℝ) y)
  have he := (hasDerivAt_const (0:ℝ) (embed (increment R e α g))).inner ℝ
    (hy.inverse C.smooth a)
  have ht := hh.fun_add he
  simp only [inner_zero_left,inner_zero_right,zero_add,add_zero,inner_neg_right,
    S.adj,inv_inv,map_zero] at ht
  simp_rw [product C hS h R,map_add,← R.lift,inner_add_left,evaluate,embed_increment,sub_eq_add_neg]
  simp only [embed_increment] at ht
  exact ht

end QINilpotent.PaperI.Window
