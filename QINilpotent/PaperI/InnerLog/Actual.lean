module

public import QINilpotent.PaperI.InnerLog.Centred

/-! The intrinsic integral reads off the discrepancy of any actual gauged cocycle. -/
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

include r strong hN hx s hα D in
theorem Twisted.inner_ae (l : Dual ℝ M) (kill : ∀ z ∈ derived d N, l z = 0)
    (g : G) (hg : mean μ (α (e.exp.symm g)) ∈ N) :
    ⇑(Scalar.integral e S ((fluct.comp α).flip l) g) =ᵐ[μ]
      fun ω => l (F.adjust x g ω - mean μ (α (e.exp.symm g))) := by
  obtain ⟨Q⟩ := split_exists D
  obtain ⟨p,hp⟩ := (realise _ (fun f => hx.poly.all.linear f 2 (by simp))).exists
  have he := hp.unique (rep_real p)
  have hv : (r.change Q (hx.poly.all.congr he)).Velocity e α := s.congr he
  have hh := hv.inner_ae D (show (r.change Q (hx.poly.all.congr he)).Acts S from r)
    strong hN l kill hα g hg
  exact hh.trans (by filter_upwards [F.adjust_congr he g] with ω hw; rw [hw]; rfl)

end Cocycle

end QINilpotent.PaperI.Scaling
