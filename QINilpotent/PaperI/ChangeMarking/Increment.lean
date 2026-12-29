module

public import QINilpotent.PaperI.ChangeMarking.Inner

/-! Formula for the change of a first increment on the inner subgroup. -/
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

include D hN

omit [TopologicalSpace G] in
theorem change_derived {a x b : M} (ha : a ∈ N) (hx : x ∈ N) (hb : b ∈ N) :
    (b-a) - (changeLog d (a,x,b)-x) ∈ derived d N := by
  have hh : ∀ ⦃u⦄, u ∈ N → ∀ ⦃v⦄, v ∈ N → d.ad u v ∈ derived d N :=
    fun _ hu _ hv => ad_derived d hu hv
  have he := D.product_mod hN.closedUnder hh (N.neg_mem ha) hx
  have he' := D.product_mod hN.closedUnder hh
    (D.product_mem hN.closedUnder (N.neg_mem ha) hx) hb
  unfold changeLog
  convert (derived d N).neg_mem ((derived d N).add_mem he he') using 1
  abel

include r hx hy s t hα hβ

theorem Twisted.increment {z : Ω → M}
    (ez : z =ᵐ[μ] fun ω => d.relative (x ω) (y ω)) (hn : ∀ᵐ ω ∂μ, z ω ∈ N)
    (g : G) (hg : mean μ (α (e.exp.symm g)) ∈ N) (hg' : mean μ (β (e.exp.symm g)) ∈ N) :
    ∀ᵐ ω ∂μ, (F.adjust y g ω - F.adjust x g ω) - (z (F.shift g ω) - z ω) ∈ derived d N := by
  filter_upwards [ez,(F.mp g).quasiMeasurePreserving.ae_eq_comp ez,hn,
    s.adjust_mem D r hN hx hα g hg,t.adjust_mem D r hN hy hβ g hg'] with ω he he' hw ha hb
  have hk := change_derived D hN ha hw hb
  rw [he,F.between_eq] at hk
  rw [he,show z (F.shift g ω) = _ from he']
  exact hk

end Cocycle

end QINilpotent.PaperI.Scaling
