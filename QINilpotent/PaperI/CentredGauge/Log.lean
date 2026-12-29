module

public import QINilpotent.PaperI.LeastIdeal.Least

/-! Centring the first coordinate in the abelianisation of the ideal of values. -/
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

omit [FiniteDimensional ℝ M] [TopologicalSpace G] in
theorem ad_derived {x y : M} (d : ExpChart H M) (hx : x ∈ N) (hy : y ∈ N) :
    d.ad x y ∈ derived d N := Submodule.subset_span ⟨x,hx,y,hy,rfl⟩

omit [FiniteDimensional ℝ M] [TopologicalSpace G] in
theorem derived_le (hN : d.ideal N) : derived d N ≤ N := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,_,b,hb,rfl⟩
  exact hN _ hb

include D

theorem centre_log {T : Spatial S} (hN : d.ideal N) (hx : Gauge e T x)
    (h : ∀ᵐ ω ∂μ, x ω ∈ N) :
    ∃ (g : H) (p : Values M (Hilbert μ)), Realises p (post d g x) ∧
      (∀ᵐ ω ∂μ, post d g x ω ∈ N) ∧ mean μ p ∈ derived d N := by
  obtain ⟨q,hq⟩ := (realise _ (fun f => hx.poly.all.linear f 2 (by simp))).exists
  let c := -(mean μ q)
  have hc : c ∈ N := N.neg_mem (mean_mem hq h)
  have hy := gauge_post D hx (d.exp c)
  obtain ⟨p,hp⟩ := (realise _ (fun f => hy.poly.all.linear f 2 (by simp))).exists
  refine ⟨d.exp c,p,hp,?_,?_⟩
  · filter_upwards [h] with ω hw
    rw [post,d.exp.symm_apply_apply]
    exact D.product_mem hN.closedUnder hw hc
  · have hm := mean_mem (N := derived d N) (hp.sub (hq.add (ones_real c))) (by
      filter_upwards [h] with ω hw
      rw [post,d.exp.symm_apply_apply]
      exact D.product_mod hN.closedUnder (fun _ a _ b => ad_derived d a b) hw hc)
    simpa only [map_sub,map_add,mean_const,c,add_neg_cancel,sub_zero] using hm

end Cocycle

end QINilpotent.PaperI.Scaling
