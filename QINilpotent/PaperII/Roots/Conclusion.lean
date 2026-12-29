module

public import QINilpotent.PaperII.Roots.Components

/-! Paper II, Lemma red:roots. The summands are concrete spaces of
endomorphisms. The centre was defined by trace orthogonality. -/
@[expose] public section
namespace QINilpotent.PaperII.Roots
open Module Filter Topology Set Metric Variation Adapted MatrixGroup
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}

structure RootDecomposition (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) : Prop where
  central : ∀ X, X ∈ centre (alg G) ↔ X ∈ alg G ∧ ∀ Y ∈ alg G, br X Y = 0
  reductive : centre (alg G) ⊔ derived (alg G) = alg G
  direct : Disjoint (centre (alg G)) (derived (alg G))
  centreStable : Stable (centre (alg G))
  derivedStable : Stable (derived (alg G))
  perfectDerived : derived (derived (alg G)) = derived (alg G)
  torusSplit : (centre (alg G) ⊓ symmetric V) ⊔ (T ⊓ derived (alg G)) = T
  torusDirect : Disjoint (centre (alg G) ⊓ symmetric V) (T ⊓ derived (alg G))
  triangular : lowering G D ⊔ (T ⊔ skewCentraliser G T) ⊔ raising G D = alg G
  neutralDirect : Disjoint T (skewCentraliser G T)
  lowerDirect : Disjoint (lowering G D) (T ⊔ skewCentraliser G T)
  upperDirect : Disjoint (lowering G D ⊔ (T ⊔ skewCentraliser G T)) (raising G D)
  chamberStabiliser : ∀ A (h : Normalises G T A),
    A ∈ operators (Mstar G D) ↔ h.onT '' chamber G D = chamber G D
  representatives : ∀ A ∈ operators (K G),
    ∃ B ∈ operators (Mstar G D), B ∈ connectedComponentIn (operators (K G)) A
  factors : ∀ A ∈ operators G, ∃ B ∈ principal G, ∃ C ∈ operators (Mstar G D), A = B*C
  norm : ∀ (α μ : T →ₗ[ℝ] ℝ), 0 < α D → ∀ X ∈ rootSpace G T (-α), ∀ x ∈ hSpace T μ,
    (∀ Y ∈ raising G D, Y x = 0) →
    br (X†) X = frob X X • (sharp T α).val ∧ ‖X x‖^2 = frob X X * μ (sharp T α) * ‖x‖^2

theorem red_roots (hg : ClosedGroup G) (p : PolarGroup G) (t : Torus G T) (r : Regular G D) :
    RootDecomposition G D where
  central _ := mem_centre (closed_alg hg) (stable_alg hg p)
  reductive := centre_sum (closed_alg hg) (stable_alg hg p)
  direct := centre_disjoint (stable_alg hg p)
  centreStable := centre_stable (stable_alg hg p)
  derivedStable := (stable_alg hg p).derived_stable
  perfectDerived := perfect (closed_alg hg) (stable_alg hg p)
  torusSplit := t.split hg p
  torusDirect := split_disjoint T hg p
  triangular := by rw [t.neutral_sum hg p,t.triangular hg r]
  neutralDirect := t.neutral_disjoint hg
  lowerDirect := by rw [t.neutral_sum hg p]; exact t.lowering_disjoint D
  upperDirect := by rw [t.neutral_sum hg p]; exact t.raising_disjoint D
  chamberStabiliser _ h := h.chamber_iff t hg r
  representatives _ := t.meets hg p r
  factors _ := t.factors hg p r
  norm _ _ d _ a _ b := t.red_norm hg p d a b

end QINilpotent.PaperII.Roots
