module

public import QINilpotent.PaperII.SymbolCohomologyInverse.First

/-! The first relations theorem in either the vector or the contragredient convention. -/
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
variable {X Y : Vec (V →L[ℝ] V)} {r : ℂ}
    {ι : Type*} {K : ChamberC H ι} {μ θ δ : ι → ℝ}
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {R : Cohomology H n q M} {P : Gauge H n}
variable {S : Submodule ℂ (Classes H 0 n q)} {A : V →L[ℝ] V} {l : Dual ℂ (Vec M)}

variable {z : Classes H 0 n q}
variable {T U : Submodule ℝ (V →L[ℝ] V)} {Y₀ : T}
    {β γ τ : Axes (fullGroup H.horizontal) T U → ℝ}

namespace Inverse

variable {χ : T →ₗ[ℝ] ℝ}

theorem intro_relations [IsIsometricSMul G G]
    (p : Generated (fullGroup H.horizontal) Y₀ χ)
    (f : finrank ℝ (hSpace T χ) = 1) (bad : ¬ globalAffinity D) :
    ∃ U, ∃ d : Aligned H Y₀ U, ∃ τ ρ, Highest (forms d) τ ρ ∧
      (∀ q γ, HighWeight (forms d) q γ → NoHigher (forms d) τ 1 q (q • τ - γ) →
        (forms d).Simple (q • τ - γ) ∧ Mark (forms d) τ (q • τ - γ)) ∧
      (∀ q γ, HighWeight (forms d) q γ → ¬ (forms d).Simple (q • τ - γ) →
        ∃ j β, q < j ∧ (q • τ - γ) - (j • τ - β) ∈ (forms d).cone ∧
          q • τ - γ ≠ j • τ - β ∧ HighWeight (forms d) j β ∧
          (forms d).Simple (j • τ - β) ∧ Mark (forms d) τ (j • τ - β)) := by
  obtain ⟨U,⟨d⟩⟩ := aligned p.toChamber
  obtain ⟨τ,ρ,h⟩ := d.K.highest p
  obtain ⟨u,t,v⟩ := h.unit
  have n : u ≠ 0 := fun r => zero_ne_one (v ▸ (r ▸ map_zero ρ).symm)
  have a := absolute p f
  have b := transport_horizontal d.chamber.polar a h t n
  exact ⟨U,d,τ,_,b,fun _ _ => short_relation d a bad b,fun _ _ => consequence d a bad b⟩

end Inverse

end SymbolComplex.Cohom

end QINilpotent.PaperII
