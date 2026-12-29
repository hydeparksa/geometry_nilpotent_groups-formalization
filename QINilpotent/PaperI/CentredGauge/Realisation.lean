module

public import QINilpotent.PaperI.CentredGauge.Log

/-! Realising an attained ideal with a centred ordinary first coordinate. -/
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

structure Realising (N : Submodule ℝ M) (Z : Change e S d) : Prop where
  log : PolyMoments μ (rep Z.b)
  deriv : ∀ a, PolyMoments μ (rep (Z.d a))
  attained : Concentrated N Z.ψ
  centred : mean μ Z.b ∈ derived d ⊤

variable {Z : Change e S d}

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem Realising.centre {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hZ : Realising N Z) (p : M →ₗ[ℝ] V) (kill : ∀ x y, p (d.ad x y) = 0) :
    p (mean μ Z.b) = 0 := by
  have he : derived d ⊤ ≤ LinearMap.ker p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,_,y,_,rfl⟩
    exact kill _ _
  exact LinearMap.mem_ker.mp (he hZ.centred)

include D C h

theorem Marked.realising (hN : d.ideal N) (ha : F.Attained e S N) :
    ∃ Z : Change e S d, Z.θ = θ ∧ Realising N Z := by
  obtain ⟨r,x,α,hx,s,hα⟩ := ha
  obtain ⟨g,p,hp,_,hm⟩ := centre_log D (N := ⊤) (fun _ _ _ => Submodule.mem_top)
    hx (Eventually.of_forall fun _ => Submodule.mem_top)
  obtain ⟨Q⟩ := split_exists D
  have hy := gauge_post D hx g
  obtain ⟨Z,hθ,hψ,hb,hd⟩ := h.recover D C Q hy (s.post g)
  refine ⟨Z,hθ,hy.poly.congr (hb.unique (rep_real _)),hd,?_,?_⟩
  · rw [hψ]
    exact hα.conjugate D hN _
  · rwa [hb.eq hp]

theorem Marked.least_realising :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∃ (I : LieIdeal ℝ M) (Z : Change e S d),
      F.Least e S I.toSubmodule ∧ Z.θ = θ ∧ Realising I.toSubmodule Z := by
  intro _ _
  obtain ⟨I,hI⟩ := (h.least_lie D C).exists
  obtain ⟨Z,hθ,hZ⟩ := h.realising D C hI.ideal hI.attained
  exact ⟨I,Z,hI,hθ,hZ⟩

end Cocycle

end QINilpotent.PaperI.Scaling
