module

public import QINilpotent.PaperI.LeastIdeal.Split

/-! The intersection of two attained ideals is attained. -/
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
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
namespace Cocycle
variable {F : Cocycle μ G d}
variable {x y : Ω → M} {α β : L →ₗ[ℝ] Values M (Hilbert μ)}
    {N J : Submodule ℝ M}
variable (h : F.Marked e S θ)

include D C h

theorem Marked.intersection (hN : d.ideal N) (hJ : d.ideal J)
    (u : F.Attained e S N) (v : F.Attained e S J) : F.Attained e S (N ⊓ J) := by
  obtain ⟨r,x,α,hx,s,hα⟩ := u
  obtain ⟨_,y,β,hy,t,hβ⟩ := v
  obtain ⟨c,hc⟩ := s.constant_exists D r h.stationary (ideal_sup hN hJ) hx hy t
    (hα.mono le_sup_left) (hβ.mono le_sup_right)
  have hc' := adjust_relative D (ideal_sup hN hJ) hc
  obtain ⟨w,hw,h₀,h₁⟩ := interpolate D hN hJ hx (gauge_post D hy _) hc'
  obtain ⟨Q⟩ := split_exists D
  obtain ⟨γ,hγ⟩ := (h.twist D C Q hw).exists
  refine ⟨r,w,γ,hw,hγ,(s.inherit D hN hγ hα h₀).inf ?_⟩
  exact (t.post _).inherit D hJ hγ (hβ.conjugate D hJ _) h₁

end Cocycle

end QINilpotent.PaperI.Scaling
