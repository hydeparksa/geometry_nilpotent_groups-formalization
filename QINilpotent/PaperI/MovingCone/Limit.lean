module

public import QINilpotent.PaperI.MovingSlope.Rebase

/-! A uniform coarse bound upgrades pointwise convergence in split coordinates to convergence along every moving input. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)

attribute [local instance] gradedMetric graded_left
  Submodule.isClosed_of_finiteDimensional homogeneousQuotient isometric_quotient

variable {P Q} (Φ : Identification P Q)
    {R : ℕ → ℝ} (hr : Tendsto R atTop atTop) {F : ℕ → G → H}

def ConeLimit (R : ℕ → ℝ) (F : ℕ → G → H) : Prop :=
  ∀ (x : ℕ → G) (a : L), Tendsto (fun n => logAt P (R n) (x n)) atTop (𝓝 a) →
    Tendsto (fun n => logAt Q (R n) (F n (x n))) atTop (𝓝 (Φ.map a))

def PointwiseLimit (R : ℕ → ℝ) (F : ℕ → G → H) : Prop :=
  ∀ a : L, Tendsto (fun n => logAt Q (R n) (F n (e.exp (P.dil (R n) a))))
    atTop (𝓝 (Φ.map a))

include hr
variable {Φ}

omit [FiniteDimensional ℝ L] in
theorem logAt_arg (a : L) :
    Tendsto (fun n => logAt P (R n) (e.exp (P.dil (R n) a))) atTop (𝓝 a) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with n hn
  simp only [logAt,e.exp.symm_apply_apply,P.inv_cancel hn.ne']

theorem PointwiseLimit.cone (h : PointwiseLimit Φ R F) {A : ℝ}
    (upper : ∀ n x y, Controls P Q A (x⁻¹*y) ((F n x)⁻¹ * F n y)) :
    ConeLimit Φ R F := by
  intro x a hx
  let y (n : ℕ) := e.exp (P.dil (R n) a)
  have hy : Tendsto (fun n => logAt P (R n) (y n)⁻¹) atTop (𝓝 (-a)) := by
    simp_rw [logAt_neg]
    exact (logAt_arg hr a).neg
  have ht := logAt_mul_limit P hr hy hx
  rw [P.prod_neg] at ht
  have hu := logAt_controls P hr Q (fun n => upper n (y n) (x n)) ht
  have hlim := logAt_mul_limit Q hr (h a) hu
  rw [Q.prod_right] at hlim
  exact hlim.congr' (.of_forall fun n => congrArg (logAt Q (R n)) (mul_inv_cancel_left _ _))

theorem ConeLimit.sample (h : ConeLimit Φ R F) (p : Dual ℝ (letters Q)) (X : letters Q) :
    Tendsto (fun n => sample Φ p X (F n) (R n) / R n) atTop (𝓝 (p X)) := by
  have h₀ := h _ _ (logAt_line P hr (letter Φ X))
  have hl := ((p.comp (projection Q)).continuous_of_finiteDimensional.tendsto _).comp h₀
  have eq : projection Q (Φ.map (P.pr 0 (letter Φ X))) = X := by
    rw [letter_first Φ X]
    exact Subtype.ext (Subtype.ext (Q.fix_layer 0 X.val))
  rw [LinearMap.comp_apply,eq] at hl
  refine hl.congr' (.of_forall fun n => ?_)
  simp only [Function.comp_apply,LinearMap.comp_apply,logAt,projection_dil,map_smul p,
    smul_eq_mul,Moving.sample,div_eq_inv_mul]

end QINilpotent.PaperI.Moving
