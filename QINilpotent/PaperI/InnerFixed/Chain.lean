module

public import QINilpotent.PaperI.InnerFixed.Transfer

/-! Constant conjugation fixes the residual directions, so each term in one chain lies in the other. -/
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
variable (r : F.Acts S) (strong : S.Strong) (hN : d.ideal N)
    (hx : Gauge e r.spatial x) (s : F.Twisted e x α) (hα : Concentrated N α)
variable (hy : Gauge e r.spatial y) (t : F.Twisted e y β) (hβ : Concentrated N β)
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
    {U : Type*} [AddCommGroup U] [Module ℝ U] (hS : Stationary S)

include r strong hN hx s hα hy t hβ D C hS

theorem Twisted.chain_le :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (_ : I.toSubmodule = N) (V : Piece I (second I) U)
      (a : FirstMap e (avg α) I) (b : FirstMap e (avg β) I),
      Scaling.residual S β V C b ⊤ ≤ fixedLayer (avg β) V →
        ∀ j, chain (Scaling.residual S β V C b) j ≤ chain (Scaling.residual S α V C a) j := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I hi V a b first
  subst N
  obtain ⟨k,z,p,hz,ez,hn,hp,hc⟩ := s.normalise D r hS hN hx hy t hα hβ
  have hm (w) : d.Ad k⁻¹ (mean μ (β w)) - mean μ (α w) ∈ derived d I.toSubmodule := by
    have hh := s.centred_average D hN (t.post k) hα hz.poly.all ez hn r hS hp hc w
    rwa [conjugate_mean] at hh
  obtain ⟨R,hr,fix⟩ := induced D (avg β) k⁻¹ I V b
  refine compare_chain C V a b R ?_ fix first ?_
  · intro w hw
    have he : d.Ad k⁻¹ (avg β w) - avg α w ∈ derived d I.toSubmodule := hm w
    rw [derived_eq D] at he
    have ha := Ad_ideal D hN k⁻¹ hw
    refine ⟨?_,?_⟩
    · have hmem := I.sub_mem ha (second_le I he)
      rwa [sub_sub_cancel] at hmem
    · rw [hr _ hw]
      exact sub_eq_zero.mp ((map_sub V.p _ _).symm.trans (V.kill _ he))
  · intro J hJ f hf
    have hd (l : Dual ℝ U) (x : M) (hx : x ∈ derived d I.toSubmodule) :
        (l.comp V.p) x = 0 := by
      rw [derived_eq D] at hx
      rw [LinearMap.comp_apply,V.kill _ hx,map_zero]
    exact s.row_gain D r strong hN hx hα hy t hβ ez hn hp hm
      (f.comp V.p) ((f.comp R).comp V.p) (hd f) (hd _)
      (fun z hz => congrArg f (hr z hz)) hz.poly J (fun g hg => hJ hg) hf

end Cocycle

end QINilpotent.PaperI.Scaling
