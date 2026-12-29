module

public import QINilpotent.PaperII.Orbit.Chart

/-! Paper II, Lemma red:orbit. The index set consists of distinct
subspaces. Extensions are characterised on generators, equivalently by
restriction and equivariance as proved in extends_iff. -/
@[expose] public section
namespace QINilpotent.PaperII.Orbit
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {E F W : Submodule ℝ V}

structure HighestSpace (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (E : Submodule ℝ V) : Prop where
  weight : ∃ μ, E = hSpace T μ ∧ Highest G D μ ∧
    (derived (alg G) ⊓ symmetric V ≠ ⊥ → ∃ H : T, H.val ∈ derived (alg G) ∧ μ H ≠ 0)
  compression : ∀ A ∈ principal G, compress E E A ∈ middleSpan G T E
  extension : ∀ J : E →L[ℝ] E, Centralises G T J →
    ∃! M : cyclic G E →L[ℝ] cyclic G E, Extends J M
  products : ∀ (J L : E →L[ℝ] E) (M N : cyclic G E →L[ℝ] cyclic G E),
    Extends J M → Extends L N → Extends (J*L) (M*N)
  adjoints : ∀ (J : E →L[ℝ] E) (M : cyclic G E →L[ℝ] cyclic G E),
    Centralises G T J → Extends J M → Extends (J†) (M†)
  compact : orbit G E = orbit (K G) E
  chart : {F ∈ orbit (K G) E | Transverse E F} =
    (fun X => push (NormedSpace.exp X) E) '' (lowering G D : Set _)

theorem highest_space (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (r : Regular G D) (hi : Adapted.Irreducible G) (u : Highest G D μ) :
    HighestSpace G D (hSpace T μ) where
  weight := ⟨μ,rfl,u,weight_nonzero t hg p r hi u⟩
  compression _ := red_compression t hg p r u
  extension _ := red_extension t hg p r u
  products _ _ _ _ := Extends.mul
  adjoints _ _ j m := m.adjoint (fun _ a => j.compression t hg p r u a) p
  compact := orbit_eq t hg p r u
  chart := red_chart t hg p r u

structure TopOrbits (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (E : Submodule ℝ V) : Prop where
  first : E ∈ tops G D E
  finite : (tops G D E).Finite
  orthogonal : ∀ F ∈ tops G D E, ∀ W ∈ tops G D E, F ≠ W → cyclic G F ≤ (cyclic G W)ᗮ
  direct : iSupIndep (fun F : tops G D E => cyclic G F.val)
  spans : (⨆ F ∈ tops G D E, cyclic G F) = ⊤
  permutes : ∀ F ∈ tops G D E, ∀ A ∈ operators G, ∃ W ∈ tops G D E, push A (cyclic G F) = cyclic G W
  transitive : ∀ F ∈ tops G D E, ∀ W ∈ tops G D E,
    ∃ A ∈ operators (Mstar G D), push A (cyclic G F) = cyclic G W
  highest : ∀ F ∈ tops G D E, HighestSpace G D F

theorem red_orbit (hg : ClosedGroup G) (p : PolarGroup G) (hi : Adapted.Irreducible G)
    (t : Torus G T) (r : Regular G D) (u : TopWeight D μ) : TopOrbits G D (hSpace T μ) where
  first := mem_tops _ _ _
  finite := finite_tops t (u.highest G)
  orthogonal _ f _ w := summand_orthogonal t hg p r (u.highest G) f w
  direct := summand_independent t hg p r (u.highest G)
  spans := summand_span t hg p r hi (u.highest G)
  permutes _ f _ := summand_permuted t hg p r f
  transitive _ f _ w := summand_transitive f w
  highest F f := by
    obtain ⟨ν,h,rfl⟩ := translated_weight (u.highest G) f
    exact highest_space t hg p r hi h

end QINilpotent.PaperII.Orbit
