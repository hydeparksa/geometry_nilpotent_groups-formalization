module

public import QINilpotent.PaperII.AuditOnto.Tangent

/-! An embedding has the same degree as any of its Pansu differentials. In particular its image misses no open set. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Module MeasureTheory Measure Filter Topology Set Metric NNReal Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    (H : Stratified e D i c) [IsIsometricSMul G G]
    {K J : ℝ≥0} {F : G → G} {x : G} {A : G →* G}

open Degree Forms Stratified

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace G] [SecondCountableTopology G]
include H

theorem signed_embedding (hf : LipschitzWith K F) (a : AntilipschitzWith J F)
    (h : limitAt D F x A) (η : Kernel e) :
    signedIntegral μ e D F η = signedIntegral μ e D A η := by
  let P (r : ℝ) := PaperII.rescale D F x r
  let l := 𝓝[>] (0:ℝ)
  have lim (y : G) : Tendsto (Function.uncurry P) (l ×ˢ 𝓝 y) (𝓝 (A y)) :=
    rescale_variable_local hf.locallyLipschitz tendsto_fst ((h y).comp tendsto_fst) tendsto_snd
  obtain ⟨R,b⟩ := (test_compact η).isCompact.isBounded.subset_closedBall 1
  let S := closedBall (1:G) (J*R)
  have sub (U : G → G) (d : AntilipschitzWith J U) (v : U 1 = 1) :
      U ⁻¹' tsupport η.val ⊆ S := by
    intro g hg
    have m := d.le_mul_dist g 1
    rw [v] at m
    exact m.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp (b hg)) (NNReal.coe_nonneg _))
  have ub : ∀ᶠ r in l, P r ⁻¹' tsupport η.val ⊆ S := eventually_mem_nhdsWithin.mono
    fun r hr => sub (P r) (scaled_lower D a x hr) (rescale_one D F x r)
  have lip : ∀ᶠ r in l, LocallyLipschitz (P r) :=
    eventually_mem_nhdsWithin.mono fun _ hr => (rescale_lip D hf x hr).locallyLipschitz
  obtain ⟨_,ha⟩ := h.tangent.exists_lip hf.locallyLipschitz
  have eq := signed_limit H μ ha.locallyLipschitz lip lim η (compact_ball_one D _)
    (sub A (tangent_lower a h) (map_one A)) ub
  obtain ⟨r,hr,he⟩ := (eventually_mem_nhdsWithin.and eq).exists
  have hp := (Flow.closed hf a).isProperMap
  exact (signed_rescale H μ hf.locallyLipschitz (fun _ => hp.isCompact_preimage) x hr η).symm.trans he

include μ in
theorem onto_of_haar (hf : LipschitzWith K F) (a : AntilipschitzWith J F) :
    Function.Surjective F := by
  obtain ⟨x,A,h,_⟩ := (H.ae_pansu μ hf.locallyLipschitz).exists
  obtain ⟨_,ha⟩ := h.tangent.exists_lip hf.locallyLipschitz
  have bij := bijective_hom e (tangent_lower a h) ha.continuous
  have ne := det_ne e ha.continuous bij
  intro y
  by_contra miss
  have outside : (range F)ᶜ ∈ 𝓝 y := (Flow.closed hf a).isClosed_range.isOpen_compl.mem_nhds miss
  obtain ⟨u,s,b,v⟩ := test_bump (e := e) outside (subset_univ _)
  have z (g : G) : u.val (F g) = 0 := by
    by_contra hn
    exact s (subset_tsupport _ hn) (mem_range_self g)
  have l := signed_embedding H μ hf a h u
  have p := (test_cont u).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (μ := μ) (x := y) (test_compact u) b (by simp [v])
  have nz := mul_ne_zero (div_ne_zero ne (abs_ne_zero.mpr ne)) p.ne'
  apply nz
  rw [← degree_linear H μ ha bij u,← l]
  simp [signedIntegral,z]

end QINilpotent.PaperII.Audit
