module

public import QINilpotent.PaperI.ChangeMarking.Intrinsic

/-! On the first intrinsic quotient, the infinitesimal discrepancy changes by a twisted derivative. -/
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
variable (hN : d.ideal N)
    (s : F.Twisted e x α) (t : F.Twisted e y β) (hα : Concentrated N α)
    {z : Ω → M} (hz : HasMoments μ z)
    (ez : z =ᵐ[μ] fun ω => d.relative (x ω) (y ω)) (hn : ∀ᵐ ω ∂μ, z ω ∈ N)

include D s t hN ez hn

theorem Twisted.difference (a : L) : ∀ᵐ ω ∂μ, rep (β a) ω - rep (α a) ω ∈ N := by
  apply t.agreement D hN s _ a
  filter_upwards [ez,hn] with ω he hw
  exact (D.relative_mem hN _ _).mp (he ▸ hw)

include hα hz

theorem Twisted.intrinsic {a : L} {v : Ω → M}
    (hv : Rate μ (fun r ω => z (F.shift (e.exp (r • a)) ω)) z v) :
    ∀ᵐ ω ∂μ, (rep (β a) ω - rep (α a) ω) - (v ω + d.ad (mean μ (α a)) (z ω)) ∈
      derived d N := by
  obtain ⟨Q⟩ := split_exists D
  have he := hv.unique (s.between D Q t hz ez a)
  filter_upwards [hn,hα a,s.difference D hN t ez hn a,he] with ω hw ha hb hd
  rw [hd]
  exact velocity_mod D hN hw ha hb

theorem Twisted.average (r : F.Acts S) (hS : Stationary S)
    {p : Values M (Hilbert μ)} (hp : Realises p z) (a : L) :
    (mean μ (β a) - mean μ (α a)) - d.ad (mean μ (α a)) (mean μ p) ∈ derived d N := by
  obtain ⟨Q⟩ := split_exists D
  have hv := s.between D Q t hz ez a
  obtain ⟨q,hq⟩ := (realise _ (fun f => hv.velocity.linear f 2 (by simp))).exists
  have hk := hS.D_zero (gauge_graph (T := r.spatial) (e := e) (a := a) hp hq hv)
  have he := mean_mem (((rep_real (β a)).sub (rep_real (α a))).sub
    (hq.add (hp.push (d.ad (mean μ (α a))).toLinearMap)))
    (s.intrinsic D hN t hα hz ez hn hv)
  simpa only [map_sub,map_add,hk,zero_add,mean_push] using! he

theorem Twisted.centred_average (r : F.Acts S) (hS : Stationary S)
    {p : Values M (Hilbert μ)} (hp : Realises p z) (hc : mean μ p ∈ derived d N) (a : L) :
    mean μ (β a) - mean μ (α a) ∈ derived d N := by
  have h := s.average D hN t hα hz ez hn r hS hp a
  simpa only [sub_add_cancel] using (derived d N).add_mem h
    (ideal_derived D hN (mean μ (α a)) hc)

end Cocycle

end QINilpotent.PaperI.Scaling
