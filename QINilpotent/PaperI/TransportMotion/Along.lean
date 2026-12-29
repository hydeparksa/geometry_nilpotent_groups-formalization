module

public import QINilpotent.PaperI.TransportMotion.Fourth

/-! Fourth-moment continuity of the transported velocity and fourth-moment differentiation of its integral. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)} {J : Subgroup G} [J.Normal]
    {X Y : L} (P : Spatial S) (strong : S.Strong) (law : smoothLaw e)
variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {x y z : Values U (Hilbert μ)} {B : U →ₗ[ℝ] Dual ℝ U}
    {u v : ℕ → Values U (Hilbert μ)} {cost : Dual ℝ U → ℝ → Prop}
variable [FiniteDimensional ℝ U] {r : Coeff e U} (R : Parallel e r.rows)
    {F : L →ₗ[ℝ] Values U (Hilbert μ)}
    (good : ∀ X, Well (F X))

include good in
omit [FiniteDimensional ℝ U] [IsTopologicalGroup G] in
theorem varies4_linear {a : ℝ → L} (ha : Continuous a) : Varies4 (fun t => F (a t)) := by
  intro l
  let f : L →ₗ[ℝ] Fourth μ := {
    toFun X := fourth (F X l)
    map_add' X Y := by
      apply embed_injective
      rw [map_add embed,embed_fourth (good X l).all,embed_fourth (good Y l).all,
        embed_fourth (good _ l).all,map_add,LinearMap.add_apply]
    map_smul' t X := by
      apply embed_injective
      rw [map_smul embed,embed_fourth (good X l).all,embed_fourth (good _ l).all,
        map_smul,LinearMap.smul_apply]
      rfl }
  exact f.continuous_of_finiteDimensional.comp ha

include law in
omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ U] [FiniteDimensional ℝ L] in
theorem adjoint_cont (X Y : L) : Continuous (fun t : ℝ => e.Ad (e.exp (t • X)) Y) :=
  continuous_iff_continuousAt.mpr fun t => (ExpChart.Ad_deriv law X Y t).continuousAt

include P strong

omit [FiniteDimensional ℝ L] in
theorem varies4_rot (hx : Well x) {g : ℝ → G} (hg : Continuous g) :
    Varies4 (fun t => rot S (g t) (motion R (g t)) x) := by
  intro l
  have hc := Parallel.continuous_pair
    (T := fun t => (P.pull (g t)).toLinearMap.comp hx.four)
    (w := fun t => R.T (g t)⁻¹ l)
    (fun z => (P.pull_continuous strong (hx.four z)).comp hg)
    (fun z => (R.continuous l z).comp hg.inv)
  apply hc.congr
  intro t
  apply embed_injective
  change embed (P.pull (g t) (fourth (x (R.T (g t)⁻¹ l)))) = _
  rw [← P.pull_embed,embed_fourth (hx _).all,embed_fourth (hx.rot P _ _ l).all,rot_apply,
    motion_row]

include good in
omit [FiniteDimensional ℝ L] in
theorem forward_fourth (X : L) (l : Dual ℝ U) :
    HasDerivAt (fun t : ℝ => fourth (R.forward strong F (e.exp (t • X)) l))
      (fourth (F X l)) 0 := by
  let g (t : ℝ) := e.exp (t • X)
  have hg : Continuous g := e.exp.continuous.comp (continuous_id.smul continuous_const)
  let a (t : ℝ) := rot S (g t) (motion R (g t)) (F X)
  have ha : Continuous (fun t => fourth (a t l)) := varies4_rot P strong R (good X) hg l
  have h (t : ℝ) : embed (fourth (a t l)) = R.along F S X l t := by
    rw [embed_fourth ((good X).rot P _ _ l).all,rot_apply,motion_row]
    rfl
  have step (t : ℝ) : fourth (R.forward strong F (g t) l) =
      ∫ s in (0:ℝ)..t, fourth (a s l) := by
    rw [← fourth_embed (∫ s in (0:ℝ)..t, fourth (a s l))]
    congr 1
    rw [← embed.intervalIntegral_comp_comm (ha.intervalIntegrable (μ := volume) 0 t)]
    change R.c F S (e.exp (t • X)) l = _
    simp only [h,R.line]
  have d := intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 0)
    ha.aestronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
  have f : a 0 l = F X l := by
    simp only [a,g,zero_smul,e.zero,rot_apply,motion_row,inv_one,map_one,one_apply_eq_self]
  rw [f] at d
  change HasDerivAt (fun t => fourth (R.forward strong F (g t) l)) _ _
  simp_rw [step]
  exact d

end QINilpotent.PaperI.Transport
