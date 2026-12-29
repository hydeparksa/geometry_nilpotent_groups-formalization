module

public import QINilpotent.PaperI.GaugeConstant.Adjoint

/-! A constant change of gauge induces an isomorphism of the two layers. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Geometry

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
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
    (Q : Split D) (h : F.Marked e S θ)

include C Q h in
theorem Twisted.mc (hx : Gauge e h.acts.spatial x) (t : F.Twisted e x α) :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    MC e S α := by
  obtain ⟨Z,hθ,hψ,hb,hm⟩ := h.recover D C Q hx t
  have hh : F.Marked e S Z.θ := hθ.symm ▸ h
  have hr := hh.change D Q (hx.poly.all.congr (hb.unique (rep_real _))) (fun a => (hm a).all)
  rw [← hψ]
  exact hr.mc D C

omit [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ M] in
theorem unconjugate (g : H) (a : L) :
    push (d.Ad g).toLinearMap (conjugate d g α a) = α a := by
  apply LinearMap.ext
  intro l
  change α a _ = α a l
  apply congrArg (α a)
  apply LinearMap.ext
  intro x
  change l (d.Ad g (d.Ad g⁻¹ x)) = l x
  rw [← d.Ad_mul,mul_inv_cancel,d.Ad_one]

noncomputable def restore (g : H) (α : L →ₗ[ℝ] Values M (Hilbert μ)) :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ I : LieIdeal ℝ M, LayerMap I I (conjugate d g α) α := by
  intro _ _ I
  exact ⟨(d.Ad g).toLinearMap,ExpChart.Ad_ad D.smooth g,
    fun hx => Ad_ideal D (N := I.toSubmodule) (fun _ _ h => I.lie_mem h) g hx,
    unconjugate g⟩

end Cocycle

end QINilpotent.PaperI.Scaling
