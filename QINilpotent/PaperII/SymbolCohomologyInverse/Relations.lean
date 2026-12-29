module

public import QINilpotent.PaperII.SymbolCohomologyInverse.Presentation

/-! Exact comparison of the loss order and the highest weights on generating relations. -/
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

variable (p : PolarGroup (fullGroup H.horizontal))

def HighWeight (K : ChamberC H ι) (q : ℕ) (θ : ι → ℝ) :=
  θ ≠ 0 ∧ highestSpace K (⊤ : Submodule ℂ (Classes H 0 1 q)) θ ≠ ⊥

theorem relations_weight :
    HasWeight (K.transport p) 1 q θ ↔ Presentation.HasWeight K q θ := by
  obtain ⟨M,ng,ip,fd,⟨R⟩⟩ := cohomology p 1 q
  obtain ⟨P⟩ := projection p (kernel_stable H 1)
  have e (v : Presentation.Relations H q) :
      Eig (axis (K.transport p) 1 q) θ (relations K R P v) ↔
        Eig (Presentation.axis K q) θ v := by
    simp only [Eig,relations_axis,← map_smul,(relations K R P).injective.eq_iff]
  constructor
  · rintro ⟨z,t,h⟩
    obtain ⟨v,rfl⟩ := (relations K R P).surjective z
    exact ⟨_,(map_ne_zero_iff _ (relations K R P).injective).mp t,(e v).mp h⟩
  rintro ⟨v,t,h⟩
  exact ⟨_,(map_ne_zero_iff _ (relations K R P).injective).mpr t,(e v).mpr h⟩

theorem relations_high :
    HighWeight (K.transport p) q θ ↔ K.HighWeight q θ := by
  obtain ⟨P⟩ := projection p (kernel_stable H 1)
  constructor
  · rintro ⟨n,d⟩
    obtain ⟨z,m,a⟩ := Submodule.exists_mem_ne_zero_of_ne_bot d
    obtain ⟨M,ng,ip,fd,⟨R⟩⟩ := cohomology p 1 q
    obtain ⟨x,rfl⟩ := (tensor R P).surjective z
    exact .of_summit ((tensor_high p R P).mp m)
      ((map_ne_zero_iff _ (tensor R P).injective).mp a) n
  rintro ⟨n,M,ng,ip,fd,R,x,b,t⟩
  refine ⟨n,fun d => ?_⟩
  have v := (tensor_high p R P).mpr t
  rw [d,Submodule.mem_bot,map_eq_zero_iff _ (tensor R P).injective] at v
  exact b v

theorem relations_highest :
    HighWeight (K.transport p) q θ ↔ Presentation.Highest K q θ :=
  (relations_high p).trans (Presentation.highest_iff p).symm

theorem relations_noHigher :
    NoHigher (K.transport p) μ 1 q δ ↔ Presentation.NoHigher K μ q δ := by
  simp only [NoHigher,relations_weight,Presentation.NoHigher,ChamberC.transport_cone]

end Inverse

end SymbolComplex.Cohom

end QINilpotent.PaperII
