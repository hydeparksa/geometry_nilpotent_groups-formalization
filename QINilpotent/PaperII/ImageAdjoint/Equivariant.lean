module

public import QINilpotent.PaperII.ImageAdjoint.Compare

/-! Commutation on simple generators extends to the derived algebra. The image lies in that algebra as soon as its highest vector does. -/
@[expose] public section
namespace QINilpotent.PaperII.Images
open Module Set
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
variable {ι : Type*} {R : Rules ι}

namespace Source
variable (s : Source M Y μ x R)
variable {f : V →ₗ[ℝ] (V →L[ℝ] V)}

omit [FiniteDimensional ℝ V] in
def compatible (f : V →ₗ[ℝ] (V →L[ℝ] V)) : Submodule ℝ (V →L[ℝ] V) where
  carrier := {A | ∀ v, f (A v) = br A (f v)}
  zero_mem' := fun _ => by simp
  add_mem' := by
    intro A B a b v
    change f (A v + B v) = _
    rw [map_add,a v,b v,map_add br,LinearMap.add_apply]
  smul_mem' := by
    intro t A a v
    change f (t • A v) = _
    rw [map_smul,a v,map_smul br,LinearMap.smul_apply]

omit [FiniteDimensional ℝ V] in
theorem compatible_closed (f : V →ₗ[ℝ] (V →L[ℝ] V)) : BracketClosed (compatible f) := by
  intro A B a b v
  change f (A (B v) - B (A v)) = br (br A B) (f v)
  rw [map_sub,a (B v),b (A v),a v,b v,commute]

theorem equivariant {m : s.Model Z} (h : Intertwines s.peak (s.model m) f)
    (a : A ∈ derived (alg M)) (v : V) : f (A v) = br A (f v) :=
  s.generate (compatible_closed f) (fun i => ⟨h.lower i,h.raise i⟩) a v

theorem contained {m : s.Model Z} (h : Intertwines s.peak (s.model m) f)
    (z : Z ∈ derived (alg M)) (v : V) : f v ∈ derived (alg M) := by
  have b : f x = Z := h.top
  refine s.peak_spans ((derived (alg M)).comap f) (show f x ∈ _ by rwa [b]) ?_ v
  intro i y a
  change f (s.peak.F i y) ∈ derived (alg M)
  rw [h.lower]
  obtain ⟨α,p,k⟩ := s.simple i
  exact mem_derived k.1 ((closed_alg s.closed).ideal.le a)

end Source

end QINilpotent.PaperII.Images
