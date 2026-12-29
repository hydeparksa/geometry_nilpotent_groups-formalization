module

public import QINilpotent.PaperI.AreaAuxiliary.Eligible

/-! A homogeneous direction in the kernel of the physical map annihilates the sampled increment. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure
open PaperII

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    (H : Stratified e δ i c) {σ : DyadicLaw G} {w : Family e μ}
    {X Y : L} {S : Action G (Hilbert μ)}
variable {A M : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {d : ExpChart A M} {π : G →* A} {N : Submodule ℝ M}
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [IsMulRightInvariant ν]

variable {f : A → Hilbert μ}

omit [FiniteDimensional ℝ L] [IsTopologicalGroup A] in
theorem vertical (hπ : Continuous π) (hc : Continuous (f ∘ π)) (law : smoothLaw e)
    (s a : ℝ) (hz : e.logHom d π hπ X = 0)
    (he : ∀ n : ℕ, σ.linear e n X = (2^n:ℝ)^a • X) :
    D law X (paired ν (normalised σ s (f ∘ π)) (normalised_cont σ s hc)) = 0 := by
  rw [← paired_zero (ν := ν)]
  apply paired_derivative
  intro n g
  have hh (t : ℝ) : π (σ.act n (e.exp (t • X))) = 1 := by
    rw [← σ.linear_exp e,← e.exp_logHom d π hπ,map_smul (σ.linear e _),he,
      map_smul (e.logHom d π hπ),map_smul (e.logHom d π hπ),hz,
      smul_zero,smul_zero,d.zero]
  simp only [normalised,sample,Function.comp_apply,map_mul,hh,mul_one]
  exact hasDerivAt_const _ _

variable [MeasurableSpace L] [BorelSpace L] {ρ : Measure L} [IsAddHaarMeasure ρ]

omit [IsTopologicalGroup A] [FiniteDimensional ℝ L] [BorelSpace L] [IsAddHaarMeasure ρ] in
theorem high_lift (hπ : Continuous π) (hc : Continuous (f ∘ π)) (s a : ℝ)
    (he : ∀ n : ℕ, σ.linear e n X = (2^n:ℝ)^a • X)
    (hm : e.logHom d π hπ X ∈ (eligible H ρ σ
      (paired ν (normalised σ s (f ∘ π)) (normalised_cont σ s hc)) a).map
        (e.logHom d π hπ).toLinearMap) :
    High (Square μ) ρ (D (stratifiedLaw H) X
      (paired ν (normalised σ s (f ∘ π)) (normalised_cont σ s hc))) := by
  obtain ⟨Y,hY,eq⟩ := hm
  have hz : e.logHom d π hπ (X-Y) = 0 := by rw [map_sub,sub_eq_zero]; exact eq.symm
  have he' (n : ℕ) : σ.linear e n (X-Y) = (2^n:ℝ)^a • (X-Y) := by
    rw [map_sub,he,hY.2,smul_sub]
  have hh := vertical (ν := ν) hπ hc (stratifiedLaw H) s a hz he'
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at hh
  rw [hh]
  exact hY.1

end QINilpotent.PaperI.Areas
