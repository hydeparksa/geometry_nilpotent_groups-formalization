module

public import QINilpotent.PaperI.InnerFixed.Compare

/-! The transfer of a strict gain is uniform on every subgroup inside the common inner group. -/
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
    {k : H} {z : Ω → M} {p : Values M (Hilbert μ)}
    (ez : z =ᵐ[μ] fun ω => d.relative (x ω) (Cocycle.post d k y ω))
    (hn : ∀ᵐ ω ∂μ, z ω ∈ N) (hp : Realises p z)
    (hm : ∀ a, d.Ad k⁻¹ (mean μ (β a)) - mean μ (α a) ∈ derived d N)
variable (l q : Dual ℝ M) (kill : ∀ z ∈ derived d N, l z = 0)
    (kill' : ∀ z ∈ derived d N, q z = 0) (rel : ∀ z ∈ N, q z = l (d.Ad k⁻¹ z))

include r strong hN hx s hα hy t hβ D ez hn hm hp kill kill' rel

theorem Twisted.row_gain (hz : PolyMoments μ z)
    (B : Subgroup G) (hB : ∀ g ∈ B, mean μ (β (e.exp.symm g)) ∈ N)
    (ha : GainOn B (fun g i => size i (Scalar.integral e S ((fluct.comp α).flip l) g))) :
    GainOn B (fun g i => size i (Scalar.integral e S ((fluct.comp β).flip q) g)) := by
  have hu : PolyMoments μ (p l) := (hz.linear l).congr (hp l).symm
  exact GainOn.coboundary r.spatial hu (fun g hg =>
    s.row_change D r strong hN hx hα hy t hβ ez hn hp hm l q kill kill' rel g (hB g hg)) ha

end Cocycle

end QINilpotent.PaperI.Scaling
