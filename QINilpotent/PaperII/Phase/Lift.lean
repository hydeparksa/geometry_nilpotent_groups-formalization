module

public import QINilpotent.PaperII.Phase.Coordinates

/-! Adjoin the separating coordinates to the horizontal
projection. The original signed differential equation survives
with a direct sum complex structure. -/
@[expose] public section
namespace QINilpotent.PaperII.Phase
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial
open QINilpotent.PaperII.Fibres Graph PlaneCR Complex
open scoped RealInnerProductSpace InnerProduct
open Plane
open scoped ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : V →L[ℝ] V} {u : ℂ → V} {s : Set ℂ} {x y : ℂ} {ι : Type*}
variable [Fintype ι] {a : ι → ℂ → ℂ}
open ContinuousLinearMap

noncomputable def lift (u : ℂ → V) (a : ι → ℂ → ℂ) (z : ℂ) : V × (ι → ℂ) :=
  (u z,fun m => a m z)

noncomputable def structureMap (J : V →L[ℝ] V) (ι : Type*) :
    V × (ι → ℂ) →L[ℝ] V × (ι → ℂ) :=
  J.prodMap (I • ContinuousLinearMap.id ℝ (ι → ℂ))

omit [Fintype ι] in
theorem square (j : ∀ v, J (J v) = -v) (z : V × (ι → ℂ)) :
    structureMap J ι (structureMap J ι z) = -z := by
  refine Prod.ext (j _) ?_
  funext n
  change I * (I * z.2 n) = -(z.2 n)
  rw [← mul_assoc,I_mul_I,neg_one_mul]

omit [NormedSpace ℝ V] in
theorem local_lift (b : LocallyLipschitz u) (d : ∀ n, Positive s (a n)) :
    LocallyLipschitz (lift u a) := by
  apply b.prodMk
  intro x
  have c := isCompact_closedBall x 1
  choose C h using fun n => (d n).1.locallyLipschitzOn.exists_lipschitzOnWith_of_compact c
  refine ⟨Finset.univ.sup C,_,closedBall_mem_nhds x (by norm_num : (0:ℝ) < 1),?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro y m z r
  rw [dist_pi_le_iff (by positivity)]
  exact fun n => ((h n).weaken (Finset.le_sup (f := C) (Finset.mem_univ _))).dist_le_mul _ m _ r

theorem Signed.lift (b : Signed J u s) (d : ∀ n, Positive s (a n)) :
    Signed (structureMap J ι) (Phase.lift u a) s := by
  filter_upwards [b,ae_all_iff.mpr (fun n => Primitive.ae_diff (d n).1),
    ae_all_iff.mpr (fun n => (d n).2)] with x h p e
  have t := h.1.hasFDerivAt.prodMk (hasFDerivAt_pi.mpr fun n => (p n).hasFDerivAt)
  refine ⟨t.differentiableAt,?_,?_⟩
  · rw [show fderiv ℝ (Phase.lift u a) x = _ from t.fderiv]
    intro z
    exact h.2.1 (congrArg Prod.fst z)
  rw [show fderiv ℝ (Phase.lift u a) x = _ from t.fderiv]
  refine Prod.ext h.2.2 ?_
  funext n
  change fderiv ℝ (a n) x I = sign s x • (I * fderiv ℝ (a n) x 1)
  rw [sub_eq_zero.mp (e n),rot_eq,real_smul,mul_assoc]

end QINilpotent.PaperII.Phase
