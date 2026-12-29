module

public import QINilpotent.PaperI.EstimateEnergy.Smoothing
public import QINilpotent.PaperI.EstimateFlux.Size
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Integrating a smooth family of Schwartz tests against a distribution

On a compact parameter set, approximate the family by a finite collection
of fixed Schwartz functions with smooth scalar coefficients. It suffices
to approximate in the finitely many seminorms controlling the distribution.
-/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure Metric Module PaperII PaperII.Weak
open scoped ContDiff SchwartzMap Manifold

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {K : Set L}
    {F : L → 𝓢(L,ℝ)} {U : 𝓢(L,ℝ)}

private theorem finite_approx (hK : IsCompact K) (hF : Continuous F)
    (p : Seminorm ℝ 𝓢(L,ℝ)) (hp : Continuous p) {δ : ℝ} (hd : 0 < δ) :
    ∃ (I : Finset L) (ρ : I → L → ℝ), (∀ i, ContDiff ℝ ∞ (ρ i)) ∧
      ∀ y ∈ K, p (F y - ∑ i : I, ρ i y • F i.val) ≤ δ := by
  let V (a : L) := {y | p (F y - F a) < δ}
  have op (a : L) : IsOpen (V a) :=
    isOpen_lt (hp.comp (hF.sub continuous_const)) continuous_const
  have cover : K ⊆ ⋃ a, V a :=
    fun y _ => mem_iUnion.mpr ⟨y,by simp [V,hd]⟩
  obtain ⟨I,hI⟩ := hK.elim_finite_subcover V op cover
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,L) hK.isClosed
    (fun i : I => V i.val) (fun _ => op _) (by simpa only [Set.iUnion_subtype] using hI)
  refine ⟨I,fun i => ρ i,fun i => contMDiff_iff_contDiff.mp (ρ i).contMDiff,fun y hy => ?_⟩
  have small : ∀ i : I, ρ i y ≠ 0 → F y - F i.val ∈ p.closedBall 0 δ := by
    intro i hi
    have le : p (F y - F i.val) < δ := hρ i (subset_tsupport _ hi)
    exact p.mem_closedBall_zero.mpr le.le
  have h := (p.convex_closedBall 0 δ).finsum_mem (fun i => ρ.nonneg i y) (ρ.sum_eq_one hy) small
  have one : ∑ i : I, ρ i y = 1 := (finsum_eq_sum_of_fintype _).symm.trans (ρ.sum_eq_one hy)
  rw [finsum_eq_sum_of_fintype] at h
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,one,one_smul] at h
  exact p.mem_closedBall_zero.mp h

variable [MeasurableSpace L] [BorelSpace L] {ν : Measure L} [IsFiniteMeasureOnCompacts ν]

omit [FiniteDimensional ℝ L] in
private theorem integral_bound_sup (hK : IsCompact K)
    (sm : ContDiff ℝ ∞ (fun p : L × L => F p.2 p.1))
    (hU : ∀ z, U z = ∫ y in K, F y z ∂ν)
    {s : Finset (ℕ × ℕ)} {δ : ℝ} (hd : 0 < δ)
    (h : ∀ y ∈ K, s.sup (schwartzSeminormFamily ℝ L ℝ) (F y) ≤ δ) :
    s.sup (schwartzSeminormFamily ℝ L ℝ) U ≤ δ * ν.real K := by
  refine Seminorm.finset_sup_apply_le (by positivity) ?_
  rintro ⟨k,n⟩ hkn
  apply SchwartzMap.seminorm_le_bound ℝ k n U (by positivity)
  intro x
  rcases (pow_nonneg (norm_nonneg x) k).eq_or_lt with hz | hx
  · rw [← hz, zero_mul]; positivity
  have b (y : L) (hy : y ∈ K) : ‖iteratedFDeriv ℝ n (F y) x‖ ≤ δ / ‖x‖^k := by
    rw [le_div_iff₀' hx]
    apply (SchwartzMap.le_seminorm ℝ k n (F y) x).trans
    have le : schwartzSeminormFamily ℝ L ℝ (k,n) ≤ s.sup (schwartzSeminormFamily ℝ L ℝ) :=
      Finset.le_sup hkn
    exact (le (F y)).trans (h y hy)
  rw [funext hU, ← le_div_iff₀' hx, mul_div_right_comm]
  exact jet_integral (f := fun z y => F y z) sm hK x b

open Filter Topology

/-- A distribution commutes with compact integration of a jointly smooth
family of tests, once the pointwise integral has been identified as a
Schwartz function. The parameter needs no differentiability in the
Schwartz topology. -/
theorem interchange (W : 𝓢(L,ℝ) →L[ℝ] ℝ) (hK : IsCompact K) (hF : Continuous F)
    (sm : ContDiff ℝ ∞ (fun p : L × L => F p.2 p.1))
    (hU : ∀ z, U z = ∫ y in K, F y z ∂ν) :
    W U = ∫ y in K, W (F y) ∂ν := by
  obtain ⟨s,C,_,hc⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ L ℝ)
    ((normSeminorm ℝ ℝ).comp W.toLinearMap) W.continuous.norm
  let p := s.sup (schwartzSeminormFamily ℝ L ℝ)
  have cp : Continuous p := (schwartz_withSeminorms ℝ L ℝ).continuous_finsetSup_seminorm s
  have bound (T : 𝓢(L,ℝ)) : ‖W T‖ ≤ (C : ℝ) * p T := hc T
  have small : Tendsto (fun d : ℝ => (C : ℝ) * (d * ν.real K) + (C : ℝ) * d * ν.real K)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Continuous (fun d : ℝ => (C : ℝ) * (d * ν.real K) +
      (C : ℝ) * d * ν.real K) by fun_prop).continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto small
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd' : 0 < d := hd
  obtain ⟨I,ρ,hρ,approx⟩ := finite_approx hK hF p cp hd'
  let A (y : L) := ∑ i : I, ρ i y • F i.val
  let B := ∑ i : I, (∫ y in K, ρ i y ∂ν) • F i.val
  have int (a : I → ℝ) (i : I) (_ : i ∈ Finset.univ) :
      Integrable (fun y => ρ i y • a i) (ν.restrict K) :=
    ((hρ i).continuous.smul continuous_const).continuousOn.integrableOn_compact hK
  have sa : ContDiff ℝ ∞ (fun t : L × L => (F t.2 - A t.2) t.1) := by
    simp only [A,_root_.sub_apply,sum_apply,smul_apply]
    exact sm.sub (ContDiff.sum (fun i _ =>
      ((hρ i).comp contDiff_snd).smul ((F i.val).smooth'.comp contDiff_fst)))
  have eq (z : L) : (U - B) z = ∫ y in K, (F y - A y) z ∂ν := by
    have cz : Continuous (fun y => F y z) :=
      sm.continuous.comp (continuous_const.prodMk continuous_id)
    simp only [B,A,_root_.sub_apply,sum_apply,smul_apply]
    rw [hU,integral_sub (cz.continuousOn.integrableOn_compact hK)
      (integrable_finsetSum _ (int (fun i => F i.val z))),
      integral_finsetSum _ (int (fun i => F i.val z))]
    simp_rw [integral_smul_const]
  have rem : (∫ y in K, W (F y) ∂ν) - W B =
      ∫ y in K, W (F y - A y) ∂ν := by
    simp only [B,A,map_sub,_root_.map_sum,map_smul]
    rw [integral_sub (f := fun y => W (F y)) ((W.continuous.comp hF).continuousOn.integrableOn_compact hK)
      (integrable_finsetSum _ (int (fun i => W (F i.val)))),
      integral_finsetSum _ (int (fun i => W (F i.val)))]
    simp_rw [integral_smul_const]
  have ident : W U - (∫ y in K, W (F y) ∂ν) =
      W (U - B) - ∫ y in K, W (F y - A y) ∂ν := by
    rw [map_sub,← rem]; ring
  rw [ident]
  apply (norm_sub_le _ _).trans
  refine add_le_add ((bound _).trans (mul_le_mul_of_nonneg_left
    (integral_bound_sup (F := fun y => F y - A y) hK sa eq hd' approx) C.coe_nonneg)) ?_
  exact norm_setIntegral_le_of_norm_le_const hK.measure_lt_top fun y hy =>
    (bound _).trans (mul_le_mul_of_nonneg_left (approx y hy) C.coe_nonneg)

end QINilpotent.PaperI.Estimates.Heat.Energy
