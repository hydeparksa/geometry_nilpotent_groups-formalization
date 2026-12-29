module

public import QINilpotent.PaperI.ChangeMarking.Normalise

/-! The inner Lie ideal and its exponential subgroup do not depend on the realising gauge. -/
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
variable (r : F.Acts S)
variable (hS : Stationary S) (hN : d.ideal N)
    (hx : Gauge e r.spatial x) (hy : Gauge e r.spatial y)
    (s : F.Twisted e x α) (t : F.Twisted e y β)
    (hα : Concentrated N α) (hβ : Concentrated N β)

include D r hS hN hx hy s t hα hβ

theorem Twisted.inner_ideal :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ I : LieIdeal ℝ M, I.toSubmodule = N →
      FirstMap.inner (avg α) I = FirstMap.inner (avg β) I := by
  intro _ _ I he
  subst N
  exact s.inner_eq D r hS hN hx hy t hα hβ

theorem Twisted.subgroup [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {c : ℕ} (C : CentralFiltration e c) :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ I : LieIdeal ℝ M, I.toSubmodule = N →
    ∀ (u : FirstMap e (avg α) I) (v : FirstMap e (avg β) I), u.D C = v.D C := by
  intro _ _ I he u v
  ext g
  rw [u.mem_D,v.mem_D,s.inner_ideal D r hS hN hx hy t hα hβ I he]

omit hS hy t hβ in
theorem Twisted.adjust_mem (g : G) (hg : mean μ (α (e.exp.symm g)) ∈ N) :
    ∀ᵐ ω ∂μ, F.adjust x g ω ∈ N := by
  obtain ⟨Q⟩ := split_exists D
  obtain ⟨p,hp⟩ := (realise _ (fun f => hx.poly.all.linear f 2 (by simp))).exists
  have he := hp.unique (rep_real p)
  have hv : (r.change Q (hx.poly.all.congr he)).Velocity e α := s.congr he
  have ha : ∀ᵐ ω ∂μ, rep (α (e.exp.symm g)) ω ∈ N := by
    filter_upwards [hα (e.exp.symm g)] with ω hw
    simpa only [sub_add_cancel] using N.add_mem hw hg
  have hk := hv.log_mem D hN ha
  rw [e.exp.apply_symm_apply] at hk
  filter_upwards [F.adjust_congr he g,hk] with ω hw hh
  rwa [hw]

end Cocycle

end QINilpotent.PaperI.Scaling
