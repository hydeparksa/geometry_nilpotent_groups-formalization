module

public import QINilpotent.PaperI.RelativeSecond.Mean
public import QINilpotent.PaperI.TwistedSecond.Offset

/-! The comparison equations on the two layers of the given ideal hold for the measured relative logarithm. -/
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
variable (hN : d.ideal N)
    (s : F.Twisted e x α) (t : F.Twisted e y β) (hα : Concentrated N α)
    {z : Ω → M} (hz : HasMoments μ z)
    (ez : z =ᵐ[μ] fun ω => d.relative (x ω) (y ω)) (hn : ∀ᵐ ω ∂μ, z ω ∈ N)
    (r : F.Acts S) (hS : Stationary S) {p : Values M (Hilbert μ)}
    (hp : Realises p z) (hc : mean μ p ∈ derived d N)

include D s t ez hn hα hz r hS hp hc
variable {U W : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

theorem Twisted.link :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M), I.toSubmodule = N →
    ∀ (V : Piece I (second I) U) (T : Piece (second I) (third I) W),
      Relative.Link e S α β V T (push V.p p) (mean μ p) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I eq V T
  subst N
  have hn' : d.ideal I.toSubmodule := fun _ _ h => I.lie_mem h
  have hs : ∀ x ∈ derived d I.toSubmodule, x ∈ second I := by
    rw [derived_eq D]
    exact fun _ h => h
  refine ⟨(hS.iff_centred _).mpr ((mean_push _ _).trans (V.kill _ (hs _ hc))),hs _ hc,
    fun a => hs _ (s.centred_average D hn' t hα hz ez hn r hS hp hc a),?_,?_⟩
  · exact s.first_error D hn' t hα hz ez hn r hS hp hc V.p (fun _ hx => V.kill _ (hs _ hx))
      (V.act (avg α)) (fun a x hx => V.act_proj _ a x hx)
  · exact s.second_error D hn' t hα hz ez hn r hS hp hc V.p T.p (Mark.beta V T)
      (fun _ hx _ hy => T.kill _ (LieSubmodule.lie_mem_lie (I := I) hx (hs _ hy)))
      (fun _ hx _ hy => beta_proj V T hx hy)

end Cocycle

end QINilpotent.PaperI.Scaling
