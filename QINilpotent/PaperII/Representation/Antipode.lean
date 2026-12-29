module

public import QINilpotent.PaperII.Representation.Ray

/-! Variations preserving the antipodal constraint. The commutator
always kills the highest vector. A root whose sign changes also gives
an admissible skew variation. -/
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

theorem Ray.commutator (h : Ray ρ D μ w) (t : Torus G T) (hg : ClosedGroup G)
    (a : A ∈ operators (K G)) (m : ρ.act A w = -w) :
    ρ.d (br D.val (rot A D.val)) w = 0 := by
  have x := t.le D.property
  have d := mem_weight_rep.mp h.eigen D
  have e := ρ.d_rotate hg a x w
  rw [m,map_neg,d,map_smul,m,smul_neg,neg_inj] at e
  rw [ρ.d_br hg x (rot_alg hg a x),br_eq]
  change ρ.d D.val (ρ.d (rot A D.val) w) - ρ.d (rot A D.val) (ρ.d D.val w) = 0
  rw [d,e,map_smul,map_smul,d,e,sub_self]

theorem Ray.kills_conjugate (h : Ray ρ D μ w) (hg : ClosedGroup G) (a : A ∈ operators (K G))
    (m : ρ.act A w = -w) (y : rot (A†) X ∈ raising G D) : ρ.d X w = 0 := by
  have e := ρ.d_rotate hg a (raising_le _ _ y) w
  rwa [cancel_rot a,h.raises y,map_zero,m,map_neg,neg_eq_zero] at e

theorem Ray.kills_either (h : Ray ρ D μ w) (hg : ClosedGroup G)
    (n : Normalises G T A) (m : ρ.act A w = -w) (x : X ∈ rootSpace G T α)
    (u : 0 < α D ∨ 0 < α (n.onT D)) : ρ.d X w = 0 := by
  rcases u with d|d
  · exact h.raises (mem_raising d x)
  · exact h.kills_conjugate hg n.orthogonal m
      (mem_raising (by rw [n.adj_twist]; exact d) (n.adjoint.root hg x))

theorem Ray.skew_variation (h : Ray ρ D μ w) (t : Torus G T) (hg : ClosedGroup G)
    (p : PolarGroup G) (n : Normalises G T A) (m : ρ.act A w = -w)
    (x : X ∈ rootSpace G T α) (d : α D * α (n.onT D) < 0) : ρ.d (X-X†) w = 0 := by
  have e := mul_neg_iff.mp d
  have y := h.kills_either hg n m x (e.imp (fun a => a.1) (fun a => a.2))
  have z := h.kills_either hg n m (t.adj_root hg p x) (by
    simp only [LinearMap.neg_apply,neg_pos]
    exact e.symm.imp (fun a => a.1) (fun a => a.2))
  rw [map_sub]
  change ρ.d X w - ρ.d (X†) w = 0
  rw [y,z,sub_zero]

end QINilpotent.PaperII.Representation
