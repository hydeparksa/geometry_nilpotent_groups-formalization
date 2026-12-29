module

public import QINilpotent.PaperI.AuditUniform.Conversion
public import QINilpotent.PaperI.EstimateRaw.Basic

/-! Paper I, uniformity of kernels. The weak and pointwise versions retain the same number of moment conditions, for both square and single-scale norms. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Uniform
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open Scaling

variable {G L Ω : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Kernel e → ℕ → Ω → ℝ}
open PaperII
open scoped SchwartzMap

theorem family_pairing (u : Family e μ) :
    Pairing μ (fun φ n o => u n φ o) where
  scale := by
    intro φ c n
    rw [map_smul]
    exact Lp.coeFn_smul _ _
  residual := by
    intro φ r t z n
    simp only [map_sub,map_sum,map_smul]
    filter_upwards [Lp.coeFn_sub (u n φ) (∑ j, z j • u n (t j)),
      Lp.coeFn_fun_finsetSum Finset.univ (fun j => z j • u n (t j)),
      ae_all_iff.mpr (fun j => Lp.coeFn_smul (z j) (u n (t j)))] with o a b c
    rw [a,Pi.sub_apply,b]
    exact congrArg (fun x => u n φ o - x) (Finset.sum_congr rfl fun j _ => c j)

theorem raw_pairing (e : ExpChart G L) (μ : Measure Ω) (W : Raw L Ω) :
    Pairing μ (fun (φ : Kernel e) n o => W n o (asSchwartz φ)) where
  scale := fun φ c n => Eventually.of_forall fun o => by
    rw [asSchwartz_smul,map_smul,smul_eq_mul]
  residual := by
    intro φ r t z n
    let A : Kernel e →ₗ[ℝ] 𝓢(L,ℝ) :=
      ⟨⟨asSchwartz,asSchwartz_add⟩,asSchwartz_smul⟩
    refine Eventually.of_forall fun o => ?_
    change W n o (A _) = W n o (A φ) - ∑ j, z j * W n o (A (t j))
    simp only [map_sub,map_sum,map_smul,smul_eq_mul]

variable [MeasurableSpace L] {ν : Measure L} {m b : ℕ} {K : Set L}
    {φ : Kernel e} {q : Bool} {D : ℝ≥0∞ → ℝ}
variable [FiniteDimensional ℝ L] [BorelSpace L] [Measure.IsAddHaarMeasure ν]
    [IsProbabilityMeasure μ]

theorem tested_iff (u : Family e μ) :
    Outside μ q ν m (fun φ n o => u n φ o) ↔ Tested (Class μ q) ν m u := by
  constructor
  · intro a _ k
    exact a.inside (family_pairing u) k
  intro t K k
  obtain ⟨b,_,h,d⟩ := t K k
  obtain ⟨D,r,g⟩ := h.control
  exact ⟨b,D,r,OnPool.of_majorant g (fun _ _ => Lp.aestronglyMeasurable _) d⟩

theorem high_iff (u : Family e μ) :
    (∃ m, Outside μ q ν m (fun φ n o => u n φ o)) ↔ High (Class μ q) ν u :=
  exists_congr fun _ => tested_iff u

theorem raw_tested {W : Raw L Ω}
    (a : Outside μ q ν m (fun (φ : Kernel e) n o => W n o (asSchwartz φ))) :
    RawTested e μ (Class μ q) ν m W := by
  intro K k
  obtain ⟨b,B,h,f⟩ := a.inside (raw_pairing e μ W) k
  let S := {φ : Kernel e | Supported K φ ∧ Cancels ν m φ ∧ SmallTest b 1 φ}
  obtain ⟨T,ct,ts,d⟩ := dense_tests k S (fun _ hs => hs.1)
  have simul (n : ℕ) : ∀ᵐ o ∂μ, ∀ φ ∈ T, |W n o (asSchwartz φ)| ≤ B n o := by
    refine (ae_ball_iff ct).mpr (fun φ hφ => ?_)
    obtain ⟨hs,hc,ha⟩ := ts hφ
    exact f φ hs hc ha n
  refine ⟨b,B,h,?_⟩
  filter_upwards [ae_all_iff.mpr simul] with o r
  intro n φ hs hc ha
  obtain ⟨s,st,lim⟩ := d φ ⟨hs,hc,ha⟩
  exact le_of_tendsto (((W n o).continuous.tendsto _).comp lim).abs
    (Eventually.of_forall fun j => r n _ (st j))

theorem raw_high {W : Raw L Ω}
    (a : ∃ m, Outside μ q ν m (fun (φ : Kernel e) n o => W n o (asSchwartz φ))) :
    RawHigh e μ (Class μ q) ν W := by
  obtain ⟨m,r⟩ := a
  exact ⟨m,raw_tested r⟩

omit [FiniteDimensional ℝ L] [BorelSpace L] [Measure.IsAddHaarMeasure ν] in
theorem outside_of_raw {W : Raw L Ω}
    (meas : ∀ (φ : Kernel e) n, AEStronglyMeasurable (fun o => W n o (asSchwartz φ)) μ)
    (t : RawTested e μ (Class μ q) ν m W) :
    Outside μ q ν m (fun (φ : Kernel e) n o => W n o (asSchwartz φ)) := by
  intro K k
  obtain ⟨b,_,h,d⟩ := t K k
  obtain ⟨D,r,g⟩ := h.control
  refine ⟨b,D,r,OnPool.of_majorant g meas (fun φ s c z n => ?_)⟩
  exact d.mono fun _ hr => hr n φ s c z

end QINilpotent.PaperI.Estimates.Uniform
