module

public import QINilpotent.PaperII.SymbolCohomologyInverse.Relations
public import QINilpotent.PaperII.SymbolComplexDuality.Coroot

/-! A marked root has positive coroot value on the highest horizontal covector. -/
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
namespace Inverse

def Mark (K : ChamberC H ι) (μ β : ι → ℝ) :=
  β ∈ K.positiveRoots ∧ ∃ X ≠ 0, K.At (-β) X ∧ ∃ r : ℝ, 0 < r ∧
    ∀ x, Eig (fun i => horizontal H (K.axis i)) μ x →
      horizontal H (ChamberC.coroot X) x = (r : ℂ) • x

variable (p : PolarGroup (fullGroup H.horizontal))

theorem horizontal_eig :
    Eig (fun j => horizontal H ((K.transport p).axis j)) μ ((euclid V).flat u) ↔ Eig K.hor μ u := by
  simp only [Eig,ChamberC.transport_axis,horizontal_flat,← map_smul,(euclid V).flat.injective.eq_iff]

theorem mark_iff : Mark (K.transport p) μ θ ↔ K.Mark μ θ := by
  rw [Mark,K.transport_roots p]
  constructor
  · rintro ⟨m,X,n,a,r,b,t⟩
    refine ⟨m,_,(map_ne_zero_iff _ negTranspose_injective).mpr n,
      (ChamberC.transport_at p).mp a,r,b,fun y d => ?_⟩
    apply (euclid V).flat.injective
    rw [← horizontal_flat,ChamberC.coroot_negTranspose,negTranspose_negTranspose,
      t _ ((horizontal_eig p).mpr d),map_smul]
  rintro ⟨m,X,n,a,r,b,t⟩
  refine ⟨m,negTranspose V X,(map_ne_zero_iff _ negTranspose_injective).mpr n,?_,r,b,?_⟩
  · rwa [ChamberC.transport_at,negTranspose_negTranspose]
  intro y d
  obtain ⟨z,rfl⟩ := (euclid V).flat.surjective y
  rw [ChamberC.coroot_negTranspose,horizontal_flat,t _ ((horizontal_eig p).mp d),map_smul]

end Inverse

end SymbolComplex.Cohom

end QINilpotent.PaperII
