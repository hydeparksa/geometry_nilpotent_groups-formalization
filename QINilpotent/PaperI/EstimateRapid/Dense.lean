module

public import QINilpotent.PaperI.EstimateRapid.Uniform
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! A countable dense subsystem of any class of kernels supported in a
fixed compact set. This permits simultaneous almost sure estimates even
when the parameter in a change of variables is random. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {K : Set L}

theorem finite_jet [FiniteDimensional ℝ L] (n : ℕ) :
    FiniteDimensional ℝ (L [×n]→L[ℝ] ℝ) := by
  induction n with
  | zero => exact (continuousMultilinearCurryFin0 ℝ L ℝ).symm.toLinearEquiv.finiteDimensional
  | succ n ih =>
    let := ih
    exact (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (n+1) => L) ℝ).symm.toLinearEquiv.finiteDimensional

noncomputable def jetsOn (K : Set L) (φ : Kernel e) (j : ℕ) : C(K, L [×j]→L[ℝ] ℝ) :=
  ⟨fun x => iteratedFDeriv ℝ j (value φ) x.val,
    ((value_smooth φ).continuous_iteratedFDeriv (by simp)).comp continuous_subtypeVal⟩

theorem jets_control [CompactSpace K] {R : ℝ} (hR : 0 ≤ R) (bound : ∀ x ∈ K, ‖x‖ ≤ R)
    {φ ψ : Kernel e} (hφ : Supported K φ) (hψ : Supported K ψ) (k n : ℕ) :
    SchwartzMap.seminorm ℝ k n (asSchwartz φ - asSchwartz ψ) ≤
      R^k * ‖jetsOn K φ n - jetsOn K ψ n‖ := by
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (by positivity)
  intro x
  change _ * ‖iteratedFDeriv ℝ n (value φ - value ψ) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply ((value_smooth φ).of_le (by simp)).contDiffAt
    ((value_smooth ψ).of_le (by simp)).contDiffAt]
  by_cases hx : x ∈ K
  · exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (bound x hx) _)
      ((jetsOn K φ n - jetsOn K ψ n).norm_coe_le_norm ⟨x,hx⟩) (norm_nonneg _) (by positivity)
  rw [image_eq_zero_of_notMem_tsupport (fun m => hx (hφ
    (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) n m))),
    image_eq_zero_of_notMem_tsupport (fun m => hx (hψ
    (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) n m))),sub_zero,norm_zero,mul_zero]
  positivity

theorem jet_norm_aux {F : Type*} [NormedAddCommGroup F] {w : ℕ → F} {a : F}
    (h : Tendsto w atTop (𝓝 a)) : Tendsto (fun j => ‖w j - a‖) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr h)

theorem jets_tendsto (hK : IsCompact K) {φ : Kernel e} (hφ : Supported K φ)
    {s : ℕ → Kernel e} (hs : ∀ j, Supported K (s j))
    (lim : Tendsto (fun j => jetsOn K (s j)) atTop (𝓝 (jetsOn K φ))) :
    Tendsto (fun j => asSchwartz (s j)) atTop (𝓝 (asSchwartz φ)) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (f := id) continuousOn_id
  apply ((schwartz_withSeminorms ℝ L ℝ).tendsto_nhds _ _).mpr
  rintro ⟨k,n⟩ ε he
  have le := jet_norm_aux (F := C(K, L [×n]→L[ℝ] ℝ)) (w := fun j => jetsOn K (s j) n)
    (a := jetsOn K φ n) (tendsto_pi_nhds.mp lim n)
  have t := le.const_mul (|R|^k)
  rw [mul_zero] at t
  filter_upwards [t.eventually (gt_mem_nhds he)] with j hj
  exact (jets_control (abs_nonneg R) (fun x hx => (hR x hx).trans (le_abs_self R))
    (hs j) hφ k n).trans_lt hj

theorem dense_tests [FiniteDimensional ℝ L] (hK : IsCompact K) (S : Set (Kernel e))
    (hs : ∀ φ ∈ S, Supported K φ) :
    ∃ T : Set (Kernel e), T.Countable ∧ T ⊆ S ∧ ∀ φ ∈ S,
      ∃ s : ℕ → Kernel e, (∀ j, s j ∈ T) ∧
        Tendsto (fun j => asSchwartz (s j)) atTop (𝓝 (asSchwartz φ)) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : ∀ n : ℕ, FiniteDimensional ℝ (L [×n]→L[ℝ] ℝ) := finite_jet
  let F := fun φ : S => jetsOn K φ.val
  choose p hp using (rangeFactorization_surjective (f := F))
  obtain ⟨T,ct,dt⟩ := TopologicalSpace.exists_countable_dense (range F)
  refine ⟨(fun t => (p t).val) '' T,ct.image _,?_,?_⟩
  · rintro _ ⟨t,_,rfl⟩
    exact (p t).property
  intro φ hφ
  obtain ⟨s,sm,sl⟩ := mem_closure_iff_seq_limit.mp (dt (rangeFactorization F ⟨φ,hφ⟩))
  refine ⟨fun j => (p (s j)).val, fun j => mem_image_of_mem _ (sm j), jets_tendsto hK
    (hs _ hφ) (fun j => hs _ (p (s j)).property) ?_⟩
  exact (tendsto_subtype_rng.mp sl).congr' (Eventually.of_forall fun j =>
    congrArg Subtype.val (hp (s j)).symm)

end QINilpotent.PaperI.Estimates
