module

public import QINilpotent.PaperI.EstimateHeat.Octave

/-! Construction of the Schwartz primitive and the identity on all scales.
Composition with a convolution is justified by the marginal calculation. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

namespace Heat
open Operator

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c) {A : GradedScale e}
    [MeasurableSpace L] {ν : Measure L} {ι : Type*} {X : ι → L} {P : Operator ι}
    {d : ℕ} {q : ℝ} {hq : 1 < q}

theorem Solution.octave (S : Solution A ν (onS C X P) d) (hq : 1 < q) :
    Nonempty (Octave A ν (onS C X P) hq) := by
  let T := Real.sqrt (q-1)
  let μ := volume.restrict (Ioc 0 T)
  obtain ⟨b,hb,sb,eq⟩ := speed_cut d T (Real.sqrt_nonneg _)
  obtain ⟨F,hF⟩ := joint_density A hb sb (S.kernel 1)
  let s (t : ℝ) := b t • S.kernel (radius t ^ d)
  have he (t : ℝ) (x : L) : F (x,t) = s t x := by
    unfold s
    rw [hF,S.scale _ (radius_pos t)]
    rfl
  obtain ⟨G,hG,k⟩ := onS_marginal C X μ P F he
  refine ⟨S.kernel 1,marginal μ F,S.mass,?_⟩
  rw [k]
  ext x
  apply S.integral_eq hq x (g := fun t => G (x,t))
    (G.continuous.comp (continuous_const.prodMk continuous_id))
  intro t ht
  simp only [hG,s,map_smul,smul_apply,smul_eq_mul,eq t ht]

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem Octave.equation {T : 𝓢(L, ℝ) →L[ℝ] 𝓢(L, ℝ)}
    (O : Octave A ν T hq) (hom : HomogeneousS A d T)
    {r : ℝ} (hr : 0 < r) :
    A.push hr O.kernel - A.push (mul_pos hr (zero_lt_one.trans hq)) O.kernel =
      r^d • T (A.push hr O.primitive) := by
  rw [A.push_mul hr (zero_lt_one.trans hq),← map_sub,← O.identity,hom,smul_smul,mul_inv_cancel₀ (pow_pos hr _).ne',
    one_smul]

variable [BorelSpace L] [IsAddHaarMeasure ν]

theorem Octave.convolution (O : Octave A ν (onS C X P) hq)
    (hom : HomogeneousS A d (onS C X P))
    {r : ℝ} (hr : 0 < r) (f : 𝓢(L, ℝ)) :
    convS C ν f (A.push hr O.kernel) -
      convS C ν f (A.push (mul_pos hr (zero_lt_one.trans hq)) O.kernel) =
      r^d • onS C X P (convS C ν f (A.push hr O.primitive)) := by
  rw [← convS_sub,O.equation hom,convS_smul,Operator.convolution]

end Heat

end QINilpotent.PaperI.Estimates
