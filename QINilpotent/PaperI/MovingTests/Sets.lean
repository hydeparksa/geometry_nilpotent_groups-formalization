module

public import QINilpotent.PaperI.MovingTests.Theorem

/-! Use the full space as the good set after one common threshold. No exceptional points enter the ordinary box argument. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
variable {X W V : Type*} [Group X] [MetricSpace X] [IsTopologicalGroup X] [IsIsometricSMul X X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {a : ExpChart X W} {i : V →ₗ[ℝ] W} {δ : Dilations X} {n : ℕ}
    (S : Stratified a δ i n)

variable {ρ : X →* G} (hc : Continuous ρ)
attribute [local instance] gradedMetric graded_left
variable {β : V →ₗ[ℝ] Q.Layer 0} {γ : X →* Q.Point}
    (hg : Flow.Graded Q.chart (Q.Layer 0).subtype a i γ β)
variable (π : Q.Layer 0 →ₗ[ℝ] V) (restore : ∀ v, β (π v) = v)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Cocycle μ G d}
    (reg : UniformFirst e (ordinary F (Q.project 0))) {A : ℝ≥0}
    (upper : ∀ ω x y, Controls P Q A (x⁻¹*y)
      ((originalMap F ω x)⁻¹ * originalMap F ω y))
variable (Φ : Identification P Q)
    (mark : ∀ v, Φ.map (P.pr 0 (e.exp.symm (ρ (S.horizontal.lift v)))) = (β v).val)
variable (q : W →ₗ[ℝ] M)
    (read : ∀ x ∈ stratum a i 2, q x = a.logHom Q.chart γ hg.cont x)

include hc hg restore reg upper mark read

theorem deterministic_sets :
    ∃ T : GoodSets μ (Passing S e (ordinary F (Q.project 0)) ρ β π (0 : W →ₗ[ℝ] M)
        q (1/100) (1/5)),
      ∀ᶠ R in atTop, ∀ ω, ω ∈ T.good R := by
  obtain ⟨R₀,h⟩ := eventually_atTop.1
    (deterministic_tests P Q S hc hg π restore reg upper Φ mark q read)
  let G₀ := fun R : ℝ => if max 1 R₀ ≤ R then (univ : Set Ω) else ∅
  have large : ∀ᶠ R in atTop, ∀ ω, ω ∈ G₀ R := by
    filter_upwards [eventually_ge_atTop (max 1 R₀)] with R hR ω
    simp only [G₀,ite_eq_left hR,mem_univ]
  refine ⟨⟨1,one_pos,fun R => ⌊R⌋₊,tendsto_nat_floor_atTop,G₀,?_,?_,?_⟩,large⟩
  · intro R
    unfold G₀
    split <;> simp
  · filter_upwards [eventually_ge_atTop (max 1 R₀)] with R hR
    simp only [G₀,ite_eq_left hR,compl_univ,measureReal_empty]
    positivity
  · intro R ω hω b _ r hr _
    have ht : max 1 R₀ ≤ R := by
      by_contra hn
      simp only [G₀,ite_eq_right hn,notMem_empty] at hω
    have hr' := (le_max_left _ _).trans (ht.trans hr)
    have hρ := (le_max_right _ _).trans (ht.trans (hr.trans
      (Real.self_le_rpow_of_one_le hr' (by norm_num : (1:ℝ) ≤ 1+1/100))))
    exact (h _ hρ b ⌊R⌋₊ ω).resize hr' (by norm_num) (by norm_num) le_rfl rfl

end QINilpotent.PaperI.Moving
