module

public import QINilpotent.PaperI.ListInside.Cutoff

/-! The expansion on the group and its action on vector-valued tests. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported

open Estimates

variable {G : Type*} [Group G] [MetricSpace G]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} {φ : Kernel e}
variable {K : Set L} {A B : ℝ} {m : ℕ}
variable [FiniteDimensional ℝ L] {P : Parameter} {R N M : ℝ} {k f : C_c(G, ℝ)}

structure Block (P : Parameter) (e : ExpChart G L) (R N : ℝ)
    (F : P.T → C_c(G, ℝ)) : Prop where
  regular : ∀ t, Regular e R N (F t)
  cont : Continuous (fun p : P.T × G => F p.1 p.2)

theorem block_expansion (e : ExpChart G L) (hK : IsCompact K) :
    ∃ (P : Parameter) (F : P.T → C_c(G, ℝ)) (R N : ℝ) (m : ℕ) (C : ℝ),
      Block P e R N F ∧ 0 ≤ C ∧ ∀ φ : Kernel e, Supported K φ → SmallTest m 1 φ →
        ∃ w : P.T → ℝ, Continuous w ∧ (∀ t, |w t| ≤ C) ∧
          ∀ g, φ.val g = ∫ t, w t * F t g ∂P.κ := by
  obtain ⟨R,k,hk,b⟩ := cutoff e hK
  obtain ⟨P,f,m,C,hC,h⟩ := expansion e hK ((compact_disc e R).image e.exp.symm.continuous)
  refine ⟨P,f.cut e k,R,_,m,C,⟨f.cut_regular hk,f.cut_cont e k⟩,hC,fun φ hs sm => ?_⟩
  obtain ⟨w,ct,a,q⟩ := h φ hs sm
  refine ⟨w,ct,a,fun g => ?_⟩
  have eq : φ.val g = k g * φ.val g := by
    by_cases h : e.exp.symm g ∈ K
    · have y := b _ h
      rw [e.exp.apply_symm_apply] at y
      rw [y,one_mul]
    have z := image_eq_zero_of_notMem_tsupport (fun m => h (hs m))
    rw [value,e.exp.apply_symm_apply] at z
    rw [z,mul_zero]
  rw [eq]
  by_cases hg : g ∈ disc e R
  · have t := q _ (mem_image_of_mem e.exp.symm hg)
    rw [value,e.exp.apply_symm_apply] at t
    rw [t,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _)
  simp only [Factors.cut_val,hk.outside g hg,zero_mul,mul_zero,integral_zero]

namespace Block

variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsFiniteMeasureOnCompacts ν]
    {F : P.T → C_c(G, ℝ)} (b : Block P e R N F)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {u : G → Y}

include b

theorem continuous (ν : Measure G) [IsFiniteMeasureOnCompacts ν] (hu : Continuous u) :
    Continuous (fun t => ∫ g, F t g • u g ∂ν) := by
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support (f := fun t g => F t g • u g)
    (compact_disc e R) (b.cont.smul (hu.comp continuous_snd)).continuousOn
  intro t g _ hg
  rw [(b.regular t).outside _ hg,zero_smul]

theorem exchange (ν : Measure G) [IsFiniteMeasureOnCompacts ν] [CompleteSpace Y]
    (hu : Continuous u) {w : P.T → ℝ} (hw : Continuous w)
    (eq : ∀ g, φ.val g = ∫ t, w t * F t g ∂P.κ) :
    (∫ g, φ.val g • u g ∂ν) = ∫ t, w t • (∫ g, F t g • u g ∂ν) ∂P.κ := by
  have : SigmaCompactSpace G := e.exp.symm.isClosedEmbedding.sigmaCompactSpace
  have : SecondCountableTopology G := e.exp.symm.secondCountableTopology
  let Z := fun t g => (w t * F t g) • u g
  have ct : Continuous (Function.uncurry Z) :=
    ((hw.comp continuous_fst).mul b.cont).smul (hu.comp continuous_snd)
  have sup : HasCompactSupport (Function.uncurry Z) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ.prod (compact_disc e R))
    rintro ⟨t,g⟩ hg
    refine ⟨mem_univ _,?_⟩
    by_contra ng
    exact hg (by simp only [Function.uncurry,Z,(b.regular t).outside _ ng,mul_zero,zero_smul])
  have hi := ct.integrable_of_hasCompactSupport sup (μ := P.κ.prod ν)
  calc
    _ = ∫ g, ∫ t, Z t g ∂P.κ ∂ν := by simp_rw [eq,← integral_smul_const]; rfl
    _ = ∫ t, ∫ g, Z t g ∂ν ∂P.κ := (integral_integral_swap hi).symm
    _ = _ := by simp only [Z,mul_smul,integral_smul]

end Block

end QINilpotent.PaperI.Transfer
