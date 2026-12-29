module

public import QINilpotent.PaperI.LeastIdeal.Constant

/-! A linear lift of the relative logarithm modulo the second ideal. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsTopologicalGroup H] {m : ℕ} (D : CentralFiltration d m)
variable [IsProbabilityMeasure μ]
namespace Cocycle
variable {F : Cocycle μ G d}
variable {x y : Ω → M} {α β : L →ₗ[ℝ] Values M (Hilbert μ)}
    {N J : Submodule ℝ M}

omit [FiniteDimensional ℝ M] in
theorem lift_sum (N J : Submodule ℝ M) :
    ∃ p : M →ₗ[ℝ] M, (∀ v, p v ∈ N) ∧ ∀ v ∈ N ⊔ J, p v - v ∈ J := by
  let f := J.mkQ.comp N.subtype
  obtain ⟨s,hs⟩ := split_boundary f
  refine ⟨N.subtype.comp (s.comp J.mkQ),fun v => (s (J.mkQ v)).property,?_⟩
  intro v hv
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hv
  have he : J.mkQ (a+b) = f ⟨a,ha⟩ := by
    rw [map_add,show J.mkQ b = 0 from (Submodule.Quotient.mk_eq_zero J).mpr hb,add_zero]
    rfl
  apply (Submodule.Quotient.mk_eq_zero J).mp
  change J.mkQ _ = 0
  rw [map_sub]
  change f (s (J.mkQ (a+b))) - J.mkQ (a+b) = 0
  rw [he,hs,sub_self]

include D

omit [TopologicalSpace G] [IsProbabilityMeasure μ] in
theorem adjust_relative (hN : d.ideal N) {c : M}
    (h : ∀ᵐ ω ∂μ, d.relative (x ω) (y ω) - c ∈ N) :
    ∀ᵐ ω ∂μ, d.relative (x ω) (post d (d.exp (-c)) y ω) ∈ N := by
  filter_upwards [h] with ω hw
  have he := D.product_congr hN hw (by simp : -c - -c ∈ N)
  have f : d.product (d.relative (x ω) (y ω),-c) =
      d.relative (x ω) (post d (d.exp (-c)) y ω) := by
    simp [ExpChart.product,ExpChart.relative,post_exp,mul_assoc]
  have z : d.product (c,-c) = 0 := by
    apply d.exp.injective
    simp [ExpChart.product,d.neg,d.zero]
  rwa [f,z,sub_zero] at he

theorem interpolate {T : Spatial S} (hN : d.ideal N) (hJ : d.ideal J)
    (hx : Gauge e T x) (hy : Gauge e T y)
    (h : ∀ᵐ ω ∂μ, d.relative (x ω) (y ω) ∈ N ⊔ J) :
    ∃ w, Gauge e T w ∧ (∀ᵐ ω ∂μ, w ω - x ω ∈ N) ∧ (∀ᵐ ω ∂μ, w ω - y ω ∈ J) := by
  obtain ⟨p,hp,kp⟩ := lift_sum N J
  obtain ⟨Q⟩ := split_exists D
  refine ⟨_,hx.product Q ((hx.relative Q hy).linear p),?_,?_⟩
  · apply Eventually.of_forall
    intro ω
    have hr := D.product_congr hN (by simp : x ω - x ω ∈ N)
      (by rw [sub_zero]; exact hp _ : p (d.relative (x ω) (y ω)) - 0 ∈ N)
    simpa [ExpChart.product,d.zero] using hr
  · filter_upwards [h] with ω hw
    have hr := D.product_congr hJ (by simp : x ω - x ω ∈ J) (kp _ hw)
    simpa [ExpChart.product,ExpChart.relative] using hr

end Cocycle

end QINilpotent.PaperI.Scaling
