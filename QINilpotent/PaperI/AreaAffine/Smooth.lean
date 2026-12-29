module

public import QINilpotent.PaperI.AreaAffine.Correction

/-! A unit-mass smoothing test with vanishing linear moments, stable under list dilations. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure
open PaperII
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {ι : Type*} [Fintype ι] (H : Stratified e δ i c) (v : Basis ι ℝ V)
    {w : Family e μ} {φ : Kernel e}
variable [MeasurableSpace L] [BorelSpace L] {ρ : Measure L} [IsAddHaarMeasure ρ]

def Centred (ρ : Measure L) [IsAddHaarMeasure ρ] (φ : Kernel e) : Prop :=
  massMap ρ φ = 1 ∧ ∀ l : L →L[ℝ] ℂ, density ρ l.continuous φ = 0

theorem centred_exists (e : ExpChart G L) (ρ : Measure L) [IsAddHaarMeasure ρ] :
    ∃ φ : Kernel e, Centred ρ φ := by
  obtain ⟨ψ,hψ⟩ := mass_one ρ e
  let θ := OrthogonalAction.reflect ψ
  refine ⟨(2:ℝ)⁻¹ • (ψ + θ),?_,fun l => ?_⟩
  · have hθ : massMap ρ θ = 1 := (reflect_mass ψ ρ).trans hψ
    change massMap ρ ψ = 1 at hψ
    rw [map_smul,map_add,hψ,hθ,smul_eq_mul]
    norm_num
  have eq : density ρ l.continuous θ = -density ρ l.continuous ψ := by
    refine (reflect_moment ψ ρ l).trans ?_
    simp only [map_neg,smul_neg,integral_neg]
    rfl
  rw [map_smul,map_add,eq,add_neg_cancel,smul_zero]

noncomputable def dilate (σ : DyadicLaw G) (a : ℤ) (φ : Kernel e) : Kernel e := by
  refine ⟨σ.expand e a (weight φ),?_,(σ.expand e a (weight φ)).hasCompactSupport',subset_univ _⟩
  have hs := (contDiff_const (c := σ.factor e a)).mul
    ((value_smooth φ).comp (σ.linear e (-a)).contDiff)
  simpa only [smooth,Function.comp_def,value,σ.linear_exp,σ.expand_val,weight_val] using! hs

omit [IsTopologicalGroup G] in
theorem Centred.dilate (h : Centred ρ φ) (σ : DyadicLaw G) (a : ℤ) :
    Centred ρ (dilate σ a φ) := by
  constructor
  · refine Eq.trans ?_ h.1
    simpa only [smul_eq_mul,mul_one] using!
      σ.expand_chart e ρ a (weight φ) (fun _ => (1 : ℝ))
  intro l
  exact (σ.expand_chart e ρ a (weight φ) l).trans (h.2 (l.comp (σ.linear e a)))

theorem Centred.balanced (h : Centred ρ φ) (σ : DyadicLaw G) (a : ℤ) :
    φ - Areas.dilate σ a φ ∈ balanced H ρ := by
  rw [mem_balanced]
  have k := h.dilate σ a
  constructor
  · change massMap ρ _ = 0
    rw [map_sub,h.1,k.1,sub_self]
  intro l
  rw [map_sub,h.2,k.2,sub_self]

end QINilpotent.PaperI.Areas
