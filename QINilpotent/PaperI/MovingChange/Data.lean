module

public import QINilpotent.PaperI.AuditMoving.Physical
public import QINilpotent.PaperI.MovingResult.Agreement
public import QINilpotent.PaperI.AuditHull.Ergodic

/-! Paper I §18. Compare two choices of smoothing by testing their
rebased maps on long rays. Only the first derivative at the identity
will be needed on either compact space of samples. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure Hull
open scoped NNReal

universe u
variable {G H : Type*} [Group G] [MetricSpace G] [Group H] [MetricSpace H]
    {L : Type u} {M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}
    {Ω : Type u} [TopologicalSpace Ω] {T : Motion G Ω}
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    {c m : ℕ} {C : CentralFiltration e c} {D : CentralFiltration d m}
    (P : Split C) (Q : Split D)

/-- A continuous family of based maps, with the right action of rebasing. -/
structure Samples (T : Motion G Ω) (e : ExpChart G L) (d : ExpChart H M) where
  map : Ω → G → H
  cont : Continuous (fun z : G × Ω => map z.2 z.1)
  based : ∀ ω, map ω 1 = 1
  cocycle : ∀ ω g k, map ω (g*k) = map ω g * map (T.act g ω) k
  metric : ∃ K R, ∀ ω, QuasiIsometry K R (map ω)
  jet : Ω → L →L[ℝ] M
  at_zero : ∀ ω x, HasDerivAt (fun t : ℝ => d.exp.symm (map ω (e.exp (t • x)))) (jet ω x) 0
  jet_cont : Continuous jet

namespace Samples
variable (F : Samples T e d)

noncomputable def slope (x : L) (n : ℕ) (ω : Ω) : M :=
  dy n • Q.pr 0 (d.exp.symm (F.map ω (Cocycle.atRay e n x)))

variable [FiniteDimensional ℝ M]

omit [IsTopologicalGroup G] in
theorem slope_cont (x : L) (n : ℕ) : Continuous (F.slope Q x n) :=
  continuous_const.smul ((Q.pr 0).continuous_of_finiteDimensional.comp
    (d.exp.symm.continuous.comp (F.cont.comp (continuous_const.prodMk continuous_id))))

noncomputable def error (x : L) (y : M) (n : ℕ) : C(Ω,ℝ) :=
  ⟨fun ω => ‖F.slope Q x n ω - y‖, ((F.slope_cont Q x n).sub continuous_const).norm⟩

omit [IsTopologicalGroup G] in
theorem double (x : L) (n : ℕ) (ω : Ω) :
    F.slope Q x (n+1) ω = (1/2 : ℝ) • (F.slope Q x n ω +
      F.slope Q x n (T.act (Cocycle.atRay e n x) ω)) := by
  have ha (g h : H) :
      Q.pr 0 (d.exp.symm (g*h)) = Q.pr 0 (d.exp.symm g) + Q.pr 0 (d.exp.symm h) := by
    have q := abelian_product D (Q.project 0) Q.ordinary.kill (d.exp.symm g) (d.exp.symm h)
    rw [ExpChart.product,d.exp.apply_symm_apply,d.exp.apply_symm_apply] at q
    exact congrArg Subtype.val q
  have h : Cocycle.atRay e (n+1) x = Cocycle.atRay e n x * Cocycle.atRay e n x := by
    rw [Cocycle.atRay,radius_step,e.line]
    rfl
  simp only [slope,h,F.cocycle,ha,dy_step,mul_smul,smul_add]

omit [IsTopologicalGroup G] in
/-- Each slope is an average of unit increments on the compact hull. -/
theorem bound [CompactSpace Ω] (x : L) (y : M) :
    ∃ B, ∀ n z, ‖F.error Q x y n z‖ ≤ B := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn (F.slope_cont Q x 0).continuousOn
  have h (n : ℕ) (z : Ω) : ‖F.slope Q x n z‖ ≤ B := by
    induction n generalizing z with
    | zero => exact hB z (mem_univ _)
    | succ n ih =>
      rw [F.double,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
      exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (ih _) (ih _)))
        (by norm_num : (0:ℝ) ≤ 1 / 2)).trans (by linarith)
  refine ⟨B + ‖y‖,fun n z => ?_⟩
  change ‖‖F.slope Q x n z - y‖‖ ≤ _
  rw [norm_norm]
  exact (norm_sub_le _ _).trans (add_le_add_left (h n z) _)

variable [MeasurableSpace Ω]

noncomputable def first (ν : ProbabilityMeasure Ω) : P.Layer 0 →ₗ[ℝ] Q.Layer 0 :=
  (Q.project 0).comp ((∫ ω, F.jet ω ∂(ν : Measure Ω)).toLinearMap.comp (P.Layer 0).subtype)

variable [FiniteDimensional ℝ L] [BorelSpace Ω] {μ : ProbabilityMeasure Ω}
variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    {σ : Measure K} (a : T.Resolution μ σ)

def Agrees : Prop :=
  ∃ U : P.Layer 0 →ₗ[ℝ] Q.Layer 0,
    ∀ᵐ k ∂σ, ∀ x ∈ common P, F.first P Q (a.law k) x = U x

end Samples

end QINilpotent.PaperI.Moving
