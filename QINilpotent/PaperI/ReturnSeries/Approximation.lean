module

public import QINilpotent.PaperI.ReturnSeries.Synthesis

/-! The signed mass-one kernel converges strongly to the identity at vanishing scales. -/
@[expose] public section
namespace QINilpotent.PaperI.Returns
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure Estimates Transfer
open PaperII (Dilations Stratified OrthogonalAction)
open PaperII.OrthogonalAction (diff)
open Areas (Bound BoxCost sample sample_cont paired shifted shifted_cont atHeight atHeight_apply)
open scoped CompactlySupported

variable {G L V ι : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {σ : DyadicLaw G} {w : ι → L} {a : ι → ℝ}
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} {H : Stratified e δ i c}
    {φ ψ : Kernel e} {m : ℕ}
variable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {x y : Hilbert μ} {f : G → Hilbert μ}
    {s : ℝ} {α : ι → Hilbert μ}

variable {D ρ : ℝ} (hσ : Shrinks σ e D ρ)

omit [IsTopologicalGroup G] in
include hσ in
theorem shrink_line (n : ℕ) (g : G) :
    Tendsto (fun j : ℕ => σ.act ((n:ℤ)-j) g) atTop (𝓝 1) := by
  apply (tendsto_add_atTop_iff_nat n).mp
  have b (j : ℕ) :
      ‖e.exp.symm (σ.act ((n:ℤ)-↑(j+n)) g)‖ ≤ D * ρ^j * ‖e.exp.symm g‖ := by
    have q := hσ.bound n (↑(j+n : ℕ)) (by omega) g
    simpa only [decay,Nat.cast_add,show (n:ℤ)-(↑j+n) = -↑j by omega,
      Int.natAbs_neg,Int.natAbs_natCast] using q
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one hσ.ratio hσ.small
  have h := (t.const_mul D).mul_const ‖e.exp.symm g‖
  rw [mul_zero,zero_mul] at h
  have w := squeeze_zero_norm b h
  simpa only [Function.comp_def,e.exp.apply_symm_apply,e.zero] using
    (e.exp.continuous.tendsto _).comp w

variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsHaarMeasure ν]
    [IsInvInvariant ν] (hS : S.Strong)

include hσ in
theorem dual_limit (hm : ∫ g, φ.val g ∂ν = 1) (x : Hilbert μ) (n : ℕ) :
    Tendsto (fun j : ℕ => dual ν σ hS φ ((n:ℤ)-j) x) atTop (𝓝 x) := by
  let k := reflect (weight φ)
  have he : (∫ g, k g • x ∂ν) = x := by
    rw [integral_smul_const,mass_reflect,show ∫ g, weight φ g ∂ν = 1 from hm,one_smul]
  have ha (j : ℕ) := (σ.kernel_int ν hS k ((n:ℤ)-j) x).aestronglyMeasurable
  have b (j : ℕ) : ∀ᵐ g ∂ν, ‖k g • S.T (σ.act ((n:ℤ)-j) g) x‖ ≤ |k g| * ‖x‖ :=
    ae_of_all _ fun g => by rw [norm_smul,S.norm,Real.norm_eq_abs]
  have u (g : G) : Tendsto (fun j : ℕ => k g • S.T (σ.act ((n:ℤ)-j) g) x) atTop
      (𝓝 (k g • x)) := by
    have z := ((hS x).tendsto _).comp (shrink_line hσ n g)
    simpa only [S.one,Function.comp_def] using (tendsto_const_nhds (x := k g)).smul z
  have d := tendsto_integral_of_dominated_convergence (fun g => |k g| * ‖x‖) ha
    ((weight_int ν k).abs.mul_const _) b (ae_of_all _ u)
  rw [he] at d
  exact d

end QINilpotent.PaperI.Returns
