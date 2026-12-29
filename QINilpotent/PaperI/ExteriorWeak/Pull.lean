module

public import QINilpotent.PaperI.ExteriorWeak.Curl

/-! Integration by parts after pulling a weak curl back to a dilated
list. The test vectors live on the physical action throughout. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Scaling Areas Transfer
open scoped RealInnerProductSpace
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)} {R : FourthAction S}
    {X Y : L} {u : Fourth μ} {d : L →ₗ[ℝ] Fourth μ}
variable {V W Z : G → Hilbert μ} {f : G → ℝ}
    {H M : Type*} [Group H] [MetricSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d' : ExpChart H M}
    {P Q : M} [MeasurableSpace H] [BorelSpace H] (ν : Measure H)
    [IsHaarMeasure ν] [SFinite ν] [IsMulRightInvariant ν]
    (hd : smoothLaw d')

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem ScalarLine.parts {r : H → G} {a : ℝ} (h : ScalarLine e X V u f)
    (hv : Continuous V) (hr : Continuous r) (ha : a ≠ 0) (hu : embed u ≠ 0)
    (flow : ∀ g t, r (g * d'.exp (t • P)) = r g * e.exp ((a*t) • X))
    (φ : Kernel d') :
    ∫ g, φ.val g * f (r g) ∂ν =
      a⁻¹ * -⟪Transfer.pair ν _ (hv.comp hr) (testField hd univ P φ),embed u⟫ := by
  let y := embed u
  let w (g : H) := ⟪V (r g),y⟫ • y
  let z (g : H) := (a * f (r g)) • y
  have hw : Continuous w := ((hv.comp hr).inner (𝕜 := ℝ) (continuous_const (y := y))).smul (continuous_const (y := y))
  have hz : Continuous z := (continuous_const.mul (h.cont.comp hr)).smul continuous_const
  have line (g : H) : HasDerivAt (fun t : ℝ => w (g * d'.exp (t • P))) (z g) 0 := by
    have hh := (h.line (r g)).scomp_of_eq (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_mul a)
      (mul_zero a).symm
    simpa only [w,z,flow,y,Function.comp_def,smul_eq_mul,mul_one] using hh.smul_const y
  have he := by_parts hd ν hw hz P line φ
  simp only [Transfer.pair_apply,w,z,smul_smul,integral_smul_const] at he
  rw [← neg_smul] at he
  have hh := smul_left_injective ℝ hu he
  simp only [mul_left_comm (φ.val _) a,integral_const_mul] at hh
  rw [Transfer.pair_apply,real_inner_comm,← integral_inner (pair_int ν _ (hv.comp hr) _)]
  simp only [real_inner_smul_left,Function.comp_apply,real_inner_comm _ (embed u)]
  rw [← hh]
  exact (inv_mul_cancel_left₀ ha _).symm

variable {a b : ℝ} (r : ℕ → H → G) (hr : ∀ n, Continuous (r n))

noncomputable def pulled (hv : Continuous V) : Family d' μ :=
  paired ν (fun n => V ∘ r n) (fun n => hv.comp (hr n))

include hr hd

theorem Curl.pull (strong : S.Strong) (law : smoothLaw e) (h : Curl e R X Y V W Z)
    (x : ∀ n g t, r n (g * d'.exp (t • P)) = r n g * e.exp (((2^n:ℝ)^b*t) • X))
    (y : ∀ n g t, r n (g * d'.exp (t • Q)) = r n g * e.exp (((2^n:ℝ)^a*t) • Y)) :
    atHeight b (D hd P (pulled ν r hr h.v)) -
      atHeight a (D hd Q (pulled ν r hr h.w)) = pulled ν r hr h.z := by
  funext n
  apply LinearMap.ext
  intro φ
  apply separate_four R strong law
  intro u d hd'
  by_cases hu : embed u = 0
  · rw [hu,inner_zero_right,inner_zero_right]
  obtain ⟨f,g,hf,hg,he⟩ := h.weak _ _ hd'
  rw [Pi.sub_apply,LinearMap.sub_apply,atHeight_apply,atHeight_apply,
    D_apply,D_apply,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    inner_neg_left,inner_neg_left]
  unfold pulled paired
  rw [← hf.parts ν hd h.v (hr n) (by positivity) hu (x n),
    ← hg.parts ν hd h.w (hr n) (by positivity) hu (y n),Transfer.pair_apply,
    real_inner_comm (embed u) _,← integral_inner (pair_int ν _ (h.z.comp (hr n)) φ)]
  have it {j : G → ℝ} (hj : Continuous j) : Integrable (fun t => φ.val t * j (r n t)) ν :=
    ((test_cont φ).mul (hj.comp (hr n))).integrable_of_hasCompactSupport
      (test_compact φ).mul_right
  rw [← integral_sub (it hf.cont) (it hg.cont)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only [Function.comp_apply]
  rw [← mul_sub,he,real_inner_smul_right,real_inner_comm _ (embed u)]

end Exterior

end QINilpotent.PaperI
