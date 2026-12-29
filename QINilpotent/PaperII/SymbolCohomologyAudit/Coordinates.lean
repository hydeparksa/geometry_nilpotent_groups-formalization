module

public import QINilpotent.PaperII.SymbolCohomologyAudit.Minimal
public import QINilpotent.PaperII.SymbolComplexTraceRoots.Independent

/-! Uniqueness of the loss coordinates for an arbitrary choice of positive roots. -/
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
namespace Manuscript

variable (p : PolarGroup (fullGroup H.horizontal))
include p

theorem coefficients_unique (K : ChamberC H ι) : Function.Injective K.combine := by
  intro r s t
  have v := Fintype.linearIndependent_iffₛ.mp (TraceRoots.simple_independent p K)
    (fun b => (r b : ℝ)) (fun b => (s b : ℝ))
  simp only [Nat.cast_smul_eq_nsmul] at v
  exact funext fun b => Nat.cast_injective (R := ℝ) (v t b)

theorem loss_coordinates (a : Inverse.Irreducible H) (h : Inverse.Highest K μ ρ)
    (t : Inverse.HasWeight K n q θ) :
    ∃! c : K.Node → ℕ, (∑ i, c i • i.val) = q • μ - θ := by
  obtain ⟨r,v⟩ := t.coordinates p a h
  exact ⟨r,v,fun _ n => coefficients_unique p K (n.trans v.symm)⟩

theorem coefficientwise (b d : K.Node → ℕ) (u : (∑ i, b i • i.val) = θ)
    (v : (∑ i, d i • i.val) = δ) : AtMost K θ δ ↔ ∀ i, b i ≤ d i := by
  constructor
  · rintro ⟨b',d',t,s,z⟩
    rwa [coefficients_unique p K (u.trans t.symm),coefficients_unique p K (v.trans s.symm)]
  exact fun m => ⟨b,d,u,v,m⟩

end Manuscript

end SymbolComplex.Cohom

end QINilpotent.PaperII
