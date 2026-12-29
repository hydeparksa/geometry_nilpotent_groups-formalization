module

public import QINilpotent.PaperII.SymbolCohomologyCriterion.Loss

/-! The theorem on first relations in terms of actual highest-vector subspaces of second cohomology. -/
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


def HighWeight (K : ChamberC H ι) (q : ℕ) (θ : ι → ℝ) :=
  θ ≠ 0 ∧ highestSpace K (⊤ : Submodule ℂ (Classes H 0 1 q)) θ ≠ ⊥

theorem high_iff (p : PolarGroup (fullGroup H.horizontal)) (her : K.Hermitian) :
    HighWeight K q θ ↔ K.HighWeight q θ := by
  obtain ⟨P⟩ := projection p (kernel_stable H 1)
  constructor
  · rintro ⟨n,d⟩
    obtain ⟨z,u,v⟩ := Submodule.exists_mem_ne_zero_of_ne_bot d
    obtain ⟨M,ng,ip,fd,⟨R⟩⟩ := cohomology p 1 q
    obtain ⟨l,rfl⟩ := (realise R P).surjective z
    exact .of_row p her ((realised_high R P).mp ⟨u,v⟩).2 n
  intro t
  obtain ⟨n,M,ng,ip,fd,R,l,u⟩ := t.row p her
  have m : row l ∈ rows R P ⊤ := mem_rows.mpr Submodule.mem_top
  obtain ⟨a,v⟩ := (realised_high R P).mpr ⟨m,u⟩
  exact ⟨n,fun e => v ((Submodule.mem_bot ℂ).mp (e ▸ a))⟩

section
variable [IsIsometricSMul G G] (d : Aligned H Y₀ U) (x₀ : Absolute H)
    (bad : ¬ globalAffinity D) (h : d.K.Highest τ ρ)
include x₀ bad h

theorem short_relation (t : HighWeight d.K q γ) (v : NoHigher d.K τ 1 q (q • τ - γ)) :
    d.K.Simple (q • τ - γ) ∧ d.K.Mark τ (q • τ - γ) :=
  d.short_relation x₀ bad h ((high_iff d.chamber.polar d.hermitian).mp t)
    ((noHigher_iff d.chamber.polar).mp v)

theorem consequence (t : HighWeight d.K q γ) (a : ¬ d.K.Simple (q • τ - γ)) :
    ∃ j β, q < j ∧ (q • τ - γ) - (j • τ - β) ∈ d.K.cone ∧ q • τ - γ ≠ j • τ - β ∧
      HighWeight d.K j β ∧ d.K.Simple (j • τ - β) ∧ d.K.Mark τ (j • τ - β) := by
  obtain ⟨j,β,v,b,u,m,s,r⟩ := d.consequence x₀ bad h
    ((high_iff d.chamber.polar d.hermitian).mp t) a
  exact ⟨j,β,v,b,u,(high_iff d.chamber.polar d.hermitian).mpr m,s,r⟩

end

end SymbolComplex.Cohom

end QINilpotent.PaperII
