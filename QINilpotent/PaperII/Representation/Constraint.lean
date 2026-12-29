module

public import QINilpotent.PaperII.Representation.Antipode

/-! Maximising under the antipodal constraint. It suffices to exclude a
negative coefficient on the chamber representatives of the given subgroup. -/
@[expose] public section
namespace QINilpotent.PaperII.Representation
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    {G H : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {ρ : Rep G W} {v w : W} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ}

def NonnegativeOn (ρ : Rep G W) (w : W) (D : T) (H : Subgroup (V ≃ₗ[ℝ] V)) :=
  ∀ A ∈ operators (Mstar G D), A ∈ operators H → 0 ≤ ⟪w,ρ.act A w⟫

theorem Ray.no_antipode (h : Ray ρ D μ w) (t : Torus G T) (hg : ClosedGroup G)
    (p : PolarGroup G) (r : Regular G D) (i : Intermediate G H) (q : NonnegativeOn ρ w D H)
    (b : B ∈ operators (K H)) : ρ.act B w ≠ -w := by
  intro z
  let S := operators (K H) ∩ {A | ρ.act A w = -w}
  have c : IsCompact S := (i.closed hg).compact.inter_right
    (isClosed_eq (ρ.vector_cont w) continuous_const)
  obtain ⟨A,⟨a,m⟩,max⟩ := c.exists_isMaxOn ⟨B,b,z⟩ (height_cont D.val).continuousOn
  have g : A ∈ operators (K G) := (show operators (K H) ⊆ operators (K G) from
    Set.image_mono i.orthogonal.upper) a
  have k (X : V →L[ℝ] V) (x : X ∈ alg G) (s : X† = -X) (d : ρ.d X w = 0) (u : ℝ) :
      height D.val (flow X u * A) ≤ height D.val A := by
    refine max (show flow X u * A ∈ S from ⟨operators_mul (i.orthogonal.includes
      (hg.skew_principal x s u)) a,?_⟩)
    change ρ.act (flow X u * A) w = -w
    rw [ρ.product (hg.line x _) (mem_K.mp g).1,show ρ.act A w = -w from m,
      map_neg,ρ.fixes hg x d]
  have e : A ∈ operators (Mstar G D) := by
    apply t.maximiser hg p r g
    · have l := t.le D.property
      exact k _ (hg.bracket l (rot_alg hg g l))
        (skew_br (t.sym D.property) (by rw [rot_adj,t.sym D.property])) (h.commutator t hg g m)
    · intro n α _ d X x
      exact k _ ((alg G).sub_mem x.1 (adj_alg hg p x.1))
        (skew_difference X) (h.skew_variation t hg p n m x d)
  have f := q _ e (mem_K.mp a).1
  rw [show ρ.act A w = -w from m,inner_neg_right,real_inner_self_eq_norm_sq,h.unit] at f
  norm_num at f

end QINilpotent.PaperII.Representation
