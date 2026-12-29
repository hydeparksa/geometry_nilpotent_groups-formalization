module

public import QINilpotent.PaperI.KernelCubic.Error

/-! Linearity of the observed principal term in the marking and of the
third potential in the measurement. Both use a common representative. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Kernels
open Cuts Mark Detection Scaling Areas Transfer Powers Traces Transport Loops Ordered
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {σ : DyadicLaw G} {X : L} {S : Action G (Hilbert μ)}
    {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    {R : Powers.Potential S T} {B : Coefficients Ω U}
    [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsFiniteMeasureOnCompacts ν]
    (σ : DyadicLaw G) (e : ExpChart G L)

noncomputable def reading {W : Type*} [AddCommGroup W] [Module ℝ W]
    {F : W → G → Ω → ℝ} (v : ∀ x, Varies μ (F x))
    (rows : ∀ g ω, ∃ l : Dual ℝ W, ∀ x, F x g ω = l x) (h : ℝ) :
    W →ₗ[ℝ] Family e μ where
  toFun x := observe ν σ e h (v x)
  map_add' x y := by
    refine observe_add ν σ e h _ _ _ fun g => Eventually.of_forall fun ω => ?_
    obtain ⟨l,hl⟩ := rows g ω
    simp only [hl,map_add]
  map_smul' t x := by
    change observe ν σ e h (v (t • x)) = t • observe ν σ e h (v x)
    unfold observe
    rw [← atHeight_smul]
    apply congrArg (atHeight h)
    refine Eq.trans ?_ (paired_smul (sample_cont σ (v x).continuous) (fun _ => t))
    refine paired_congr fun n g => Lp.ext ?_
    filter_upwards [(v (t • x)).ae (σ.act n g),Lp.coeFn_smul t ((v x).field (σ.act n g)),
      (v x).ae (σ.act n g)] with ω a b c
    obtain ⟨l,hl⟩ := rows (σ.act n g) ω
    dsimp only [sample]
    rw [a,b,Pi.smul_apply,c,hl,map_smul,hl]

structure ProperK (R : Powers.Potential S T) : Prop where
  rows : ∀ g ω, ∃ l : Dual ℝ U, ∀ x, R.k x g ω = l x
  kill : ∀ x ∈ T.first, ∀ g, R.k x g =ᵐ[μ] 0

noncomputable def principal [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    (R : Powers.Potential S T) (hR : ProperK R) :
    U →ₗ[ℝ] Family e μ :=
  reading ν σ e R.main_varies (fun g ω => by
    obtain ⟨l,hl⟩ := hR.rows g ω
    refine ⟨-l + (1/2:ℝ) • T.T (R.f g ω) (R.f g ω),fun x => ?_⟩
    simp only [Potential.main,hl,LinearMap.add_apply,LinearMap.neg_apply,
      LinearMap.smul_apply,smul_eq_mul]
    ring) 1

end Kernels

end QINilpotent.PaperI
