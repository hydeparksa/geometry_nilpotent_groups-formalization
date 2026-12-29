module

public import QINilpotent.PaperII.SymbolComplexWeights.Subspace
public import QINilpotent.PaperII.SymbolComplexAction.Contraction

/-! A positive system for the complexified derived action. The chosen Cartan is diagonal over the complex numbers even in the absence of real splitness. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k r q : ℕ}
    {x y : L} {u v : V} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {X Y : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}

/-- Irreducibility on the complexified horizontal space. -/
def Absolute (H : Stratified e D i c) :=
  ∀ S : Submodule ℂ (Vec V),
    (∀ X ∈ semisimpleC (fullGroup H.horizontal), ∀ u ∈ S, dv H X u ∈ S) → S = ⊥ ∨ S = ⊤

/-- A real spanning family for the Cartan on which all horizontal weights are real.
The centraliser of a regular member is exactly the complex Cartan. -/
structure ChamberC (H : Stratified e D i c) (ι : Type*) where
  axis : ι → Vec (V →L[ℝ] V)
  mem : ∀ t, axis t ∈ semisimpleC (fullGroup H.horizontal)
  diagonal : Diagonal (fun t => dv H (axis t))
  dir : ι
  neutral : ∀ X ∈ semisimpleC (fullGroup H.horizontal), comm V (axis dir) X = 0 →
    X ∈ Submodule.span ℂ (range axis)

namespace ChamberC
variable (K : ChamberC H ι)

noncomputable abbrev hor (t : ι) := dv H (K.axis t)
noncomputable abbrev lie (t : ι) := dl H (K.axis t)
noncomputable abbrev adj (t : ι) := comm V (K.axis t)
noncomputable abbrev ch (n : ℕ) (t : ι) := dc H n (K.axis t)
noncomputable abbrev modl (R : Cohomology H n q M) (t : ι) := dm R (K.axis t)

theorem in_alg (t : ι) : K.axis t ∈ algebraC (fullGroup H.horizontal) :=
  mem_algebra (closed_full H) (K.mem t)

def Negative (X : Vec (V →L[ℝ] V)) :=
  X ∈ semisimpleC (fullGroup H.horizontal) ∧
  ∃ r : ℝ, r < 0 ∧ comm V (K.axis K.dir) X = (r : ℂ) • X

def Positive (X : Vec (V →L[ℝ] V)) :=
  X ∈ semisimpleC (fullGroup H.horizontal) ∧
  ∃ r : ℝ, 0 < r ∧ comm V (K.axis K.dir) X = (r : ℂ) • X

def wt (σ : ι → ℝ) := ∃ x ≠ (0 : Vec V), Eig K.hor σ x

noncomputable def gaps (μ : ι → ℝ) : AddSubmonoid (ι → ℝ) :=
  AddSubmonoid.closure {δ | ∃ σ, K.wt σ ∧ μ - σ = δ}

structure Highest (μ : ι → ℝ) (α : Dual ℂ (Vec V)) : Prop where
  ne : α ≠ 0
  wt : RowEig K.hor μ α
  top : ∀ X, K.Negative X → ∀ u, α (dv H X u) = 0

structure High (R : Cohomology H n q M) (σ : ι → ℝ) (w : Dual ℂ (Vec M)) : Prop where
  ne : w ≠ 0
  wt : RowEig (K.modl R) σ w
  top : ∀ X, K.Negative X → ∀ u, w (dm R X u) = 0

end ChamberC

end SymbolComplex

end QINilpotent.PaperII
