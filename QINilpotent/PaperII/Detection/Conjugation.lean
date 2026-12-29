module

public import QINilpotent.PaperII.Detection.Unbounded

/-! The derived algebra is preserved by every component. We use both
orders of conjugation to transport the infinitesimal action. -/
@[expose] public section
namespace QINilpotent.PaperII.Detection
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Homology
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    {G H : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}

def ConjugationStable (G : Subgroup (V ≃ₗ[ℝ] V)) (U : Submodule ℝ (V →L[ℝ] V)) : Prop :=
  ∀ ⦃A B⦄, A ∈ operators G → B ∈ operators G → A*B = 1 → B*A = 1 →
    ∀ ⦃X⦄, X ∈ U → A*X*B ∈ U

omit [FiniteDimensional ℝ V] in
theorem conj_br (e : B * A = 1) (X Y : V →L[ℝ] V) :
    A * br X Y * B = br (A*X*B) (A*Y*B) := by
  simp only [br_eq,mul_sub,sub_mul,mul_assoc]
  rw [← mul_assoc B A (Y*B),← mul_assoc B A (X*B),e,one_mul,one_mul]

theorem derived_stable (hg : ClosedGroup G) : ConjugationStable G (derived (alg G)) := by
  intro A B a b e r X x
  unfold derived at x
  induction x using Submodule.span_induction with
  | mem X m =>
    obtain ⟨Y,y,Z,z,rfl⟩ := m
    rw [conj_br r]
    exact mem_derived (hg.conj a b e y) (hg.conj a b e z)
  | zero => rw [mul_zero,zero_mul]; exact Submodule.zero_mem _
  | add X Y _ _ h k => rw [mul_add,add_mul]; exact Submodule.add_mem _ h k
  | smul s X _ h => rw [mul_smul_comm,smul_mul_assoc]; exact Submodule.smul_mem _ s h

theorem ConjugationStable.perp_stable {U T : Submodule ℝ (V →L[ℝ] V)}
    (t : ConjugationStable G T) (u : ConjugationStable G U) :
    ConjugationStable G (perp T U) := by
  intro A B a b e r X x
  refine ⟨t a b e r x.1,fun Y y => ?_⟩
  rw [mul_assoc,mul_assoc,Roots.cyclic,mul_assoc]
  exact x.2 _ (u b a r e y)

theorem transport (ρ : Rep G W) (hg : ClosedGroup G) (a : A ∈ operators G)
    (b : B ∈ operators G) (e : A * B = 1) (r : B * A = 1)
    (x : X ∈ alg G) (w : W) :
    ρ.d (A*X*B) (ρ.act A w) = ρ.act A (ρ.d X w) := by
  rw [ρ.d_conj hg a b e x]
  change ((ρ.act A * ρ.d X * ρ.act B) * ρ.act A) w = _
  rw [mul_assoc,← ρ.mul b a,r,ρ.one,mul_one]
  rfl

theorem transport_back (ρ : Rep G W) (hg : ClosedGroup G) (a : A ∈ operators G)
    (b : B ∈ operators G) (e : A * B = 1) (r : B * A = 1)
    (x : X ∈ alg G) (w : W) :
    ρ.d X (ρ.act A w) = ρ.act A (ρ.d (B*X*A) w) := by
  rw [ρ.d_conj hg b a r x]
  change _ = (ρ.act A * (ρ.act B * ρ.d X * ρ.act A)) w
  rw [← mul_assoc,← mul_assoc,← ρ.mul a b,e,ρ.one,one_mul]
  rfl

def stationary (ρ : Rep G W) : Submodule ℝ W where
  carrier := {u | ∀ X ∈ derived (alg G), ρ.d X u = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun {v w} h k X x => by rw [map_add,h X x,k X x,add_zero]
  smul_mem' := fun r _ h X x => by rw [map_smul,h X x,smul_zero]

theorem stationary_invariant (ρ : Rep G W) (hg : ClosedGroup G) : Invariant ρ (stationary ρ) := by
  rintro _ ⟨a,ma,rfl⟩ v h X x
  have b := mem_operators.mpr (G.inv_mem ma)
  have m := mem_operators.mpr ma
  rw [transport_back ρ hg m b (op_inv a) (inv_op a) ((closed_alg hg).ideal.le x),
    h _ (derived_stable hg b m (inv_op a) (op_inv a) x),map_zero]

theorem Detects.moving {ρ : Rep G W} (h : Detects ρ H) (hg : ClosedGroup G)
    (p : PolarGroup G) (i : Intermediate G H) :
    ∃ u, Fixed ρ H u ∧ u ∈ (stationary ρ)ᗮ ∧ u ≠ 0 := by
  obtain ⟨v,f,X,x,m⟩ := h
  let S := stationary ρ
  let z := S.orthogonalProjectionOnto v
  refine ⟨v-z.val,?_,S.sub_starProjection_mem_orthogonal v,?_⟩
  · intro k hk
    have e : k ∈ operators G := Set.image_mono ((K_le H).trans i.upper) hk
    rw [map_sub,(stationary_invariant ρ hg).projection p e,f hk]
  · intro eq
    exact m ((sub_eq_zero.mp eq).symm ▸ z.property X x)

end QINilpotent.PaperII.Detection
