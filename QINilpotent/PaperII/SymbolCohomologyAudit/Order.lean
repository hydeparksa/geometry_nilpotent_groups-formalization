module

public import QINilpotent.PaperII.SymbolCohomologyTotal.Theorem

/-! Comparison of losses by natural simple-root coefficients. -/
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

/-- The order on losses compares every simple-root coefficient. -/
def AtMost (K : ChamberC H ι) (σ δ : ι → ℝ) :=
  ∃ b d : K.Node → ℕ, (∑ i, b i • i.val) = σ ∧ (∑ i, d i • i.val) = δ ∧
    ∀ i, b i ≤ d i

theorem atMost_iff (m : θ ∈ K.cone) : AtMost K θ δ ↔ δ - θ ∈ K.cone := by
  constructor
  · rintro ⟨b,d,u,v,t⟩
    change K.combine b = θ at u
    change K.combine d = δ at v
    have r : d = (d - b) + b := funext fun i => (Nat.sub_add_cancel (t i)).symm
    rw [← u,← v,r,map_add,add_sub_cancel_right]
    exact ChamberC.combine_mem _
  intro t
  obtain ⟨b,u⟩ := ChamberC.cone_iff.mp m
  obtain ⟨d,v⟩ := ChamberC.cone_iff.mp t
  refine ⟨b,d+b,u,?_,fun i => Nat.le_add_left _ _⟩
  change K.combine (d+b) = δ
  rw [map_add,u,v,sub_add_cancel]

def NoHigher (K : ChamberC H ι) (μ : ι → ℝ) (n q : ℕ) (δ : ι → ℝ) :=
  ∀ ⦃j⦄, q < j → ∀ ⦃θ⦄, Inverse.HasWeight K n j θ → ¬ AtMost K (j • μ - θ) δ

theorem noHigher_iff (p : PolarGroup (fullGroup H.horizontal))
    (a : Inverse.Irreducible H) (h : Inverse.Highest K μ ρ) :
    NoHigher K μ n q δ ↔ Inverse.NoHigher K μ n q δ :=
  ⟨fun t _ u _ v b => t u b ((atMost_iff (b.loss p a h)).mpr v),
    fun t _ u _ b v => t u ((atMost_iff (b.loss p a h)).mp v) b⟩

def NoHigherRelation (K : ChamberC H ι) (μ : ι → ℝ) (q : ℕ) (δ : ι → ℝ) :=
  ∀ ⦃j⦄, q < j → ∀ ⦃θ⦄, Presentation.HasWeight K j θ → ¬ AtMost K (j • μ - θ) δ

theorem noHigherRelation_iff (a : Absolute H) (h : K.Highest μ ρ) :
    NoHigherRelation K μ q δ ↔ Presentation.NoHigher K μ q δ :=
  ⟨fun t _ u _ v b => t u b ((atMost_iff (b.loss a h)).mpr v),
    fun t _ u _ b v => t u ((atMost_iff (b.loss a h)).mp v) b⟩

end Manuscript

end SymbolComplex.Cohom

end QINilpotent.PaperII
