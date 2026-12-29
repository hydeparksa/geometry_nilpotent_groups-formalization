module

public import QINilpotent.PaperII.ShortDirectional.Rows

/-! A homogeneous system with an analytic family of characteristic directions has polynomial solutions when both factors span. -/
@[expose] public section
namespace QINilpotent.PaperII.ShortDirectional
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Weak
variable {V E S : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [FiniteDimensional ℝ V] {x : S → V} {a : S → E}
    {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [MeasurableSpace L] [BorelSpace L] (ν : Measure L)
    [IsAddHaarMeasure ν]

theorem polynomial (b : AnalyticOnNhd ℝ x univ) (d : Submodule.span ℝ (range x) = ⊤)
    (u : ∀ q : E →ₗ[ℝ] ℂ, Continuous (fun t => q (a t)))
    (f : Submodule.span ℝ (range a) = ⊤) (m : E →ₗ[ℝ] Functional e univ)
    (s : ∀ t, horizontal (stratifiedLaw H) univ i (x t) (m (a t)) = 0) :
    ∃ n, ∀ z, ∃ p, Poly n p ∧ Represents ν (m z) p := by
  let v := finBasis ℝ V
  let w := finBasis ℝ E
  let q : E →ₗ[ℝ] V →ₗ[ℝ] Functional e univ := LinearMap.mk₂ ℝ
    (fun z y => horizontal (stratifiedLaw H) univ i y (m z))
    (fun _ _ _ => by rw [map_add,map_add])
    (fun _ _ _ => by rw [map_smul,LinearMap.map_smul_of_tower])
    (fun _ _ _ => by rw [map_add,LinearMap.add_apply])
    (fun _ _ _ => by rw [map_smul,LinearMap.smul_apply])
  have sol : Projected.apply (entries v w x a)
      (fun p => horizontal (stratifiedLaw H) univ i (v p.2) (m (w p.1))) = 0 :=
    funext fun t => (read v w x a q t).trans (s t)
  have : ConnectedSpace G := e.exp.surjective.connectedSpace e.exp.continuous
  obtain ⟨n,k⟩ := Projected.polynomial _ H v (free v w x a b d u f) ν
  refine ⟨n,fun z => ?_⟩
  induction z using FiniteType.Frame.extend_basis w with
  | zero => rw [map_zero]; exact ⟨_,.zero _,.zero⟩
  | add y z j l =>
    obtain ⟨_,p,h⟩ := j
    obtain ⟨_,r,t⟩ := l
    rw [map_add]
    exact ⟨_,p.add r,h.add t⟩
  | smul r z h =>
    obtain ⟨_,p,j⟩ := h
    rw [map_smul]
    exact ⟨_,p.smul r,j.smul r⟩
  | base j => exact k univ isOpen_univ isConnected_univ (fun j => m (w j)) sol j

end QINilpotent.PaperII.ShortDirectional
