module

public import QINilpotent.PaperI.HullMeasure.Face

/-! Restriction to an invariant measurable piece preserves stationarity. An extreme law therefore assigns invariant events probability zero or one. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric

variable {G Ω : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω]

namespace Motion
variable (T : Motion G Ω)

variable (ν : ProbabilityMeasure Ω) {A : Set Ω}

noncomputable def piece (hA : (ν : Measure Ω) A ≠ 0) : ProbabilityMeasure Ω :=
  ⟨((ν : Measure Ω) A)⁻¹ • (ν : Measure Ω).restrict A, by
    constructor
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hA (measure_ne_top _ _)⟩

theorem piece_law (hν : ν ∈ T.laws ⊤) (hs : MeasurableSet A)
    (inv : ∀ g, T.act g ⁻¹' A =ᵐ[(ν : Measure Ω)] A) (hn : (ν : Measure Ω) A ≠ 0) :
    piece ν hn ∈ T.laws ⊤ := by
  rw [T.mem_top] at hν ⊢
  intro g
  have res := (hν g).restrict_preimage hs
  rw [Measure.restrict_congr_set (inv g)] at res
  exact res.smul_measure _

omit [BorelSpace Ω] in
theorem piece_integral (hn : (ν : Measure Ω) A ≠ 0) (f : C(Ω,ℝ)) :
    (ν : Measure Ω).real A * (∫ x, f x ∂(piece ν hn : Measure Ω)) =
      ∫ x in A, f x ∂(ν : Measure Ω) := by
  let μ := (ν : Measure Ω)
  change μ.real A * (∫ x, f x ∂((μ A)⁻¹ • μ.restrict A)) = _
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    measureReal_def,← mul_assoc, mul_inv_cancel₀ (ENNReal.toReal_pos hn
      (measure_ne_top _ _)).ne',one_mul]

variable [CompactSpace Ω]

theorem cut (hν : ν ∈ T.laws ⊤) (hs : MeasurableSet A)
    (inv : ∀ g, T.act g ⁻¹' A =ᵐ[(ν : Measure Ω)] A)
    (hn : (ν : Measure Ω) A ≠ 0) (hn' : (ν : Measure Ω) Aᶜ ≠ 0) :
    T.Mixture ν (piece ν hn) (piece ν hn') where
  left := T.piece_law ν hν hs inv _
  right := T.piece_law ν hν hs.compl (fun g => (inv g).compl) _
  blend := by
    let μ := (ν : Measure Ω)
    refine ⟨μ.real A,μ.real Aᶜ,ENNReal.toReal_pos hn (measure_ne_top _ _),
      ENNReal.toReal_pos hn' (measure_ne_top _ _),?_,?_⟩
    · rw [measureReal_add_measureReal_compl hs]
      simp [μ]
    · intro f
      have hf : Integrable f μ :=
        f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [piece_integral ν hn, piece_integral ν hn',
        ← integral_add_measure (hf.restrict (s := A)) (hf.restrict (s := Aᶜ)),
        Measure.restrict_add_restrict_compl hs]

theorem dichotomy (hν : ν ∈ T.laws ⊤) (extreme : ∀ ρ σ, T.Mixture ν ρ σ → ν = ρ)
    (hs : MeasurableSet A) (inv : ∀ g, T.act g ⁻¹' A =ᵐ[(ν : Measure Ω)] A) :
    (ν : Measure Ω) A = 0 ∨ (ν : Measure Ω) Aᶜ = 0 := by
  by_contra! h
  have he := extreme _ _ (T.cut ν hν hs inv h.1 h.2)
  apply h.2
  calc
    _ = (piece ν h.1 : Measure Ω) Aᶜ :=
      congrArg (fun τ : ProbabilityMeasure Ω => (τ : Measure Ω) Aᶜ) he
    _ = 0 := by
      change (((ν : Measure Ω) A)⁻¹ • (ν : Measure Ω).restrict A) Aᶜ = 0
      rw [smul_apply,Measure.restrict_apply hs.compl]
      simp

end Motion

end QINilpotent.PaperI.Hull
