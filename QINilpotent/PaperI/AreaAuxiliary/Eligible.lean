module

public import QINilpotent.PaperI.AreaDoubled.Theorem
public import QINilpotent.PaperI.ListLetters.Weighted
public import QINilpotent.PaperI.InnerScaling.Second

/-! On the auxiliary list, brackets of high directions of weight one are high directions of weight two. -/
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
variable [MeasurableSpace L] [BorelSpace L] {ρ : Measure L} [IsAddHaarMeasure ρ]

noncomputable def eligible (H : Stratified e δ i c) (ρ : Measure L) (σ : DyadicLaw G)
    (w : Family e μ) (a : ℝ) : Submodule ℝ L where
  carrier := {x | High (Square μ) ρ (D (stratifiedLaw H) x w) ∧
    ∀ n : ℕ, σ.linear e n x = (2^n:ℝ)^a • x}
  zero_mem' := by
    refine ⟨?_,fun n => by rw [map_zero,smul_zero]⟩
    rw [map_zero,LinearMap.zero_apply]
    exact .zero (squareCosts μ) _
  add_mem' := by
    rintro x y ⟨a,b⟩ ⟨c,d⟩
    refine ⟨?_,fun n => by rw [map_add,b,d,smul_add]⟩
    rw [map_add,LinearMap.add_apply]
    exact a.add (squareCosts μ) c
  smul_mem' := by
    rintro t x ⟨a,b⟩
    refine ⟨?_,fun n => by rw [map_smul,b,smul_comm]⟩
    rw [map_smul,LinearMap.smul_apply]
    exact a.smul (squareCosts μ) t

theorem eligible_ad (hx : X ∈ eligible H ρ σ w 1) (hy : Y ∈ eligible H ρ σ w 1) :
    e.ad X Y ∈ eligible H ρ σ w 2 := by
  constructor
  · rw [D_bracket H]
    exact (hy.1.derivative (squareCosts μ) H X).sub (squareCosts μ)
      (hx.1.derivative (squareCosts μ) H Y)
  intro n
  have he : σ.linear e n (e.ad X Y) = e.ad (σ.linear e n X) (σ.linear e n Y) :=
    ExpChart.logHom_ad H.smooth H.smooth _ _ _ _
  rw [he,hx.2 n,hy.2 n,Real.rpow_one,Real.rpow_two,map_smul e.ad]
  change (2^n:ℝ) • e.ad X ((2^n:ℝ) • Y) = _
  rw [map_smul,smul_smul,pow_two]

variable {A M : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {d : ExpChart A M} {π : G →* A} {N : Submodule ℝ M}

theorem eligible_derived (hπ : Continuous π) (hd : smoothLaw d)
    (hN : N ≤ (eligible H ρ σ w 1).map (e.logHom d π hπ).toLinearMap) :
    derived d N ≤ (eligible H ρ σ w 2).map (e.logHom d π hπ).toLinearMap := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,y,hy,rfl⟩
  obtain ⟨u,hu,rfl⟩ := hN hx
  obtain ⟨v,hv,rfl⟩ := hN hy
  exact ⟨_,eligible_ad H hu hv,ExpChart.logHom_ad H.smooth hd _ _ _ _⟩

end QINilpotent.PaperI.Areas
