module

public import QINilpotent.PaperII.SymbolCohomologyAudit.Order
public import QINilpotent.PaperII.ShortTop.Line

/-! The two statements on first relations in the normalised minimal example. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Cohom
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k q : ℕ}
    {α : Dual ℂ (Vec L)} {ρ : Dual ℂ (Vec V)} {x y : Vec L} {u : Vec V}
    {B : Vec (Chain L (n+1))} {C : Vec (Chain L (n+2))} {Z : Vec (Chain L n)}
variable {X Y : Vec (V →L[ℝ] V)}
    {ι : Type*} {K : ChamberC H ι} {μ θ δ : ι → ℝ}
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {R : Cohomology H n q M} {P : Gauge H n}
variable {S : Submodule ℂ (Classes H 0 n q)} {A : V →L[ℝ] V} {l : Dual ℂ (Vec M)}

variable {z : Classes H 0 n q}
variable {T U : Submodule ℝ (V →L[ℝ] V)} {Y₀ : T}
    {β γ τ : Axes (fullGroup H.horizontal) T U → ℝ}

namespace Manuscript
open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {F : G ≃ G}

variable (r : Short.Context H vol F)
include r

theorem irreducible : Absolute H := by
  obtain ⟨_,_,_,g,u,s⟩ := r.data
  exact absolute g (r.line g u s)

theorem choices :
    ∃ (T : Submodule ℝ (V →L[ℝ] V)) (Y : T) (U : Submodule ℝ (V →L[ℝ] V))
      (d : Aligned H Y U) (τ : Axes (fullGroup H.horizontal) T U → ℝ)
      (ρ ξ : Dual ℂ (Vec V)), d.K.Highest τ ρ ∧ Inverse.Highest (Inverse.forms d) τ ξ := by
  obtain ⟨T,Y,χ,g,_,_⟩ := r.data
  obtain ⟨U,⟨d⟩⟩ := aligned g.toChamber
  obtain ⟨τ,ρ,h⟩ := d.K.highest g
  obtain ⟨u,t,v⟩ := h.unit
  have n : u ≠ 0 := fun w => zero_ne_one (v ▸ (w ▸ map_zero ρ).symm)
  exact ⟨T,Y,U,d,τ,ρ,_,h,Inverse.transport_horizontal d.chamber.polar (irreducible r) h t n⟩

variable (d : Aligned H Y₀ U)

/-- First relations in the complex graded dual of second cohomology. -/
theorem intro_relations (h : d.K.Highest τ ρ)
    (t : Presentation.Highest d.K q γ) (v : NoHigherRelation d.K τ q (q • τ - γ)) :
    d.K.Simple (q • τ - γ) ∧ d.K.Mark τ (q • τ - γ) :=
  Presentation.first_relations d (irreducible r) (CompactCase.failure r.normal) h t
    ((noHigherRelation_iff (irreducible r) h).mp v)

/-- The nontrivial highest class has a single marked simple root as its loss. -/
theorem short_relation (h : Inverse.Highest (Inverse.forms d) τ ρ)
    (t : Inverse.HighWeight (Inverse.forms d) q γ)
    (v : NoHigher (Inverse.forms d) τ 1 q (q • τ - γ)) :
    (Inverse.forms d).Simple (q • τ - γ) ∧ Inverse.Mark (Inverse.forms d) τ (q • τ - γ) :=
  Inverse.short_relation d (irreducible r) (CompactCase.failure r.normal) h t
    ((noHigher_iff r.polar (Inverse.irreducible_of_absolute r.polar (irreducible r)) h).mp v)

theorem consequence (h : Inverse.Highest (Inverse.forms d) τ ρ)
    (t : Inverse.HighWeight (Inverse.forms d) q γ)
    (a : ¬ (Inverse.forms d).Simple (q • τ - γ)) :
    ∃ j β, q < j ∧ AtMost (Inverse.forms d) (j • τ - β) (q • τ - γ) ∧
      q • τ - γ ≠ j • τ - β ∧ Inverse.HighWeight (Inverse.forms d) j β ∧
      (Inverse.forms d).Simple (j • τ - β) ∧ Inverse.Mark (Inverse.forms d) τ (j • τ - β) := by
    obtain ⟨j,β,u,v,w,m,s,b⟩ :=
      Inverse.consequence d (irreducible r) (CompactCase.failure r.normal) h t a
    obtain ⟨z,l,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot m.2
    have q : Inverse.HasWeight (Inverse.forms d) 1 j β := ⟨z,n,l.2.1⟩
    have i := Inverse.irreducible_of_absolute r.polar (irreducible r)
    exact ⟨j,β,u,(atMost_iff (q.loss r.polar i h)).mpr v,w,m,s,b⟩

end Manuscript

end SymbolComplex.Cohom

end QINilpotent.PaperII
