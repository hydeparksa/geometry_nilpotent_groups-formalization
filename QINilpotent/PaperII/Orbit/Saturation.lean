module

public import QINilpotent.PaperII.Orbit.Trivial

/-! Compact saturation of a stabiliser. The argument works for a
subspace or a positive ray. We only require multiplicativity at group
elements, so the closed condition may include singular limits. -/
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

variable {S : Set (V →L[ℝ] V)}

def saturation (G : Subgroup (V ≃ₗ[ℝ] V)) (S : Set (V →L[ℝ] V)) :=
  {A | ∃ B ∈ principal (K G), B† * A ∈ S}

theorem saturation_closed (hg : ClosedGroup G) (s : IsClosed S) :
    IsClosed (saturation G S) := by
  have : CompactSpace (principal (K G)) := isCompact_iff_compactSpace.mp hg.compact_principal
  let f (z : principal (K G) × (V →L[ℝ] V)) := (z.1.val)† * z.2
  have c : Continuous f := (continuous_subtypeVal.comp continuous_fst).star.mul continuous_snd
  have e : saturation G S = Prod.snd '' (f ⁻¹' S) := by
    ext A
    constructor
    · rintro ⟨B,hB,h⟩
      exact ⟨(⟨B,hB⟩,A),h,rfl⟩
    · rintro ⟨⟨B,A⟩,h,rfl⟩
      exact ⟨B.val,B.property,h⟩
  rw [e]
  exact isClosedMap_snd_of_compactSpace _ (s.preimage c)

theorem saturation_open (m : ∀ A ∈ operators G, ∀ B ∈ operators G, A ∈ S → B ∈ S → A*B ∈ S)
    (u : ∀ᶠ B in 𝓝 1, B ∈ operators G → B ∈ saturation G S)
    (a : A ∈ operators G) (w : A ∈ saturation G S) :
    ∀ᶠ B in 𝓝 A, B ∈ operators G → B ∈ saturation G S := by
  obtain ⟨C,c,d⟩ := w
  have k := principal_sub _ c
  have f : C† ∈ operators G := (mem_K.mp (adj_K k)).1
  obtain ⟨b,hb,e⟩ := operators_mul f a
  let g (B : V →L[ℝ] V) := C† * B * operator b⁻¹
  have t : Tendsto g (𝓝 A) (𝓝 1) := by
    have z := ((continuous_id.const_mul (C†)).mul_const (operator b⁻¹)).tendsto A
    simpa only [id_eq,← e,op_inv] using z
  filter_upwards [t.eventually u] with B v
  intro bG
  have l : g B ∈ operators G := operators_mul (operators_mul f bG) (mem_operators.mpr (G.inv_mem hb))
  obtain ⟨U,hU,q⟩ := v l
  have j := principal_sub _ hU
  have y := m _ (operators_mul (mem_K.mp (adj_K j)).1 l) _ (operators_mul f a) q d
  refine ⟨_,principal_mul c hU,?_⟩
  unfold g at y
  rw [mul_assoc,mul_assoc,← e,inv_op,mul_one] at y
  rwa [adj_mul,mul_assoc]

theorem saturate (hg : ClosedGroup G) (s : IsClosed S)
    (m : ∀ A ∈ operators G, ∀ B ∈ operators G, A ∈ S → B ∈ S → A*B ∈ S)
    (u : ∀ᶠ B in 𝓝 1, B ∈ operators G → B ∈ saturation G S) :
    principal G ⊆ saturation G S := by
  apply connected_propagation (S := principal G) (C := fun A => A ∈ saturation G S)
    isPreconnected_connectedComponentIn _ (principal_one _) (u.self_of_nhds (one_mem _))
  intro B b
  by_cases e : B ∈ saturation G S
  · filter_upwards [saturation_open m u (principal_sub _ b) e] with A a
    exact fun h => iff_of_true (a (principal_sub _ h)) e
  · filter_upwards [(saturation_closed hg s).isOpen_compl.eventually_mem e] with A a
    exact fun _ => iff_of_false a e

theorem compact_lift (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G) (r : Regular G D)
    (s : IsClosed S)
    (m : ∀ A ∈ operators G, ∀ B ∈ operators G, A ∈ S → B ∈ S → A*B ∈ S)
    (neutral : ∀ A ∈ rootSpace G T 0, NormedSpace.exp A ∈ S)
    (positive : ∀ B ∈ raising G D, NormedSpace.exp B ∈ S) (a : A ∈ principal G) :
    ∃ B ∈ principal (K G), B† * A ∈ S := by
  refine saturate hg s m ?_ a
  filter_upwards [local_compact t hg p r] with C h
  intro c
  obtain ⟨B,b,Y,y,Z,z,rfl⟩ := h c
  refine ⟨B,b,?_⟩
  rw [← mul_assoc,← mul_assoc,(mem_K.mp (principal_sub _ b)).2,one_mul]
  exact m _ (hg.exp_mem y.1) _ (hg.exp_mem (raising_le _ _ z)) (neutral _ y) (positive _ z)

end QINilpotent.PaperII.Orbit
