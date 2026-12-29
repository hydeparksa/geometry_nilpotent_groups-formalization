module

public import QINilpotent.PaperI.CycleFour.Action

/-! Continuity of an averaged vector and its derivative as functions of the input vector. -/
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
variable [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
    [ν.IsHaarMeasure] (hS : S.Strong) (law : smoothLaw e) (φ : Test e univ)

noncomputable def averageCLM (hS : S.Strong) : Hilbert μ →L[ℝ] Hilbert μ := by
  let A : Hilbert μ →ₗ[ℝ] Hilbert μ := {
    toFun x := Action.avg ν φ x S
    map_add' x y := by
      unfold Action.avg
      rw [← integral_add (Action.avg_integrable ν hS φ x) (Action.avg_integrable ν hS φ y)]
      simp only [map_add,smul_add]
    map_smul' t x := by
      unfold Action.avg
      rw [RingHom.id_apply,← integral_smul]
      simp only [map_smul,smul_comm t] }
  refine A.mkContinuous (∫ g, ‖φ.val g‖ ∂ν) (fun x => ?_)
  change ‖∫ g, φ.val g • S.T g x ∂ν‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_smul,S.norm,integral_mul_const,le_refl]

include hS law in
omit [IsProbabilityMeasure μ] in
theorem average_D_cont (a : L) : Continuous (fun x => S.D e a (Action.avg ν φ x S)) := by
  let F (x : Hilbert μ) := S.D e a (Action.avg ν φ x S)
  have hd (x u : Hilbert μ) (hu : S.Smooth e u) :
      ⟪F x,u⟫ = -⟪Action.avg ν φ x S,S.D e a u⟫ :=
    ((Action.smooth_avg ν hS φ x law).hasD law a).skew (hu.hasD law a)
  have ha := (averageCLM ν φ hS).continuous
  let D : Hilbert μ →ₗ[ℝ] Hilbert μ := {
    toFun := F
    map_add' x y := by
      apply Action.separate hS law
      intro u hu
      rw [inner_add_left,hd _ _ hu,hd _ _ hu,hd _ _ hu]
      have ht : Action.avg ν φ (x+y) S = Action.avg ν φ x S + Action.avg ν φ y S :=
        (averageCLM ν φ hS).map_add x y
      rw [ht,inner_add_left,neg_add]
    map_smul' t x := by
      apply Action.separate hS law
      intro u hu
      rw [RingHom.id_apply,real_inner_smul_left,hd _ _ hu,hd _ _ hu]
      have ht : Action.avg ν φ (t • x) S = t • Action.avg ν φ x S :=
        (averageCLM ν φ hS).map_smul t x
      rw [ht,real_inner_smul_left,mul_neg] }
  apply D.continuous_of_seq_closed_graph
  intro v x y hx hy
  apply Action.separate hS law
  intro u hu
  have hh := (hy.inner (𝕜 := ℝ) (tendsto_const_nhds (x := u)))
  have ht := ((ha.continuousAt.tendsto.comp hx).inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := S.D e a u))).neg
  exact (tendsto_nhds_unique hh (ht.congr' (Eventually.of_forall fun j =>
    (hd (v j) u hu).symm))).trans (hd x u hu).symm

end QINilpotent.PaperI.Mark
