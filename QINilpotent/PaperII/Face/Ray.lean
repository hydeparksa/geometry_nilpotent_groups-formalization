module

public import QINilpotent.PaperII.Face.Raising

/-! A common ray argument for the top and face tests. A compact
normaliser either moves the leading weight to an orthogonal one or
preserves the exposed space and fixes the original class. -/
@[expose] public section
namespace QINilpotent.PaperII.Face
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Homology Euler Stratified Retract Detection Coercivity
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    {G H : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {ρ : Rep G W} {v w : W} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ}
    {E F : Submodule ℝ V} {u : W} {S R : Set (T →ₗ[ℝ] ℝ)} {r s : ℝ} {Y₀ Z : T} {j : ℕ}

def Protects (G : Subgroup (V ≃ₗ[ℝ] V)) (ν : T →ₗ[ℝ] ℝ) (E : Submodule ℝ V) : Prop :=
  ∀ ⦃k⦄ (a : Normalises G T k), a.twist ν = ν → k ∈ preserving E

theorem leading_ray (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (i : Intermediate G H) (f : Exposes Y₀ r S) (d : Refines G Y₀ D)
    (h : Carried ρ H (faceSpace S) j u) (l : Leading ρ D ν u w) :
    Ray ρ D ν (‖w‖⁻¹ • w) := by
  refine ⟨?_,Submodule.smul_mem _ _ l.eigen,?_,?_⟩
  · have a := norm_pos_iff.mpr l.ne
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr a.le),inv_mul_cancel₀ a.ne']
  · intro X x
    rw [map_smul]
    suffices ρ.d X w = 0 by rw [this,smul_zero]
    induction x using raising_induction with
    | mem α a X x => exact leading_root t hg p i f d h l x a
    | zero => rw [map_zero]; rfl
    | add X Y _ _ g k =>
      rw [map_add,add_apply,g,k,zero_add]
  · intro X x
    have m := root_preserves f t x.1 rfl
    rw [map_smul,l.killed t hg p x.1 (h.skew hg i x.2 m),smul_zero]

theorem leading_nonnegative (t : Torus G T) (hg : ClosedGroup G)
    (h : Carried ρ H E j u) (l : Leading ρ D ν u w) (a : Protects G ν E) :
    NonnegativeOn ρ (‖w‖⁻¹ • w) D H := by
  intro k hk mk
  have n := (mem_Mstar.mp hk).1
  have v := Rep.twist t hg n l.eigen
  rw [map_smul,real_inner_smul_left,real_inner_smul_right]
  refine mul_nonneg (by positivity) (mul_nonneg (by positivity) ?_)
  by_cases eq : n.twist ν = ν
  · rw [eq] at v
    have o : k ∈ operators (K H) := mem_K.mpr ⟨mk,(mem_K.mp n.orthogonal).2⟩
    have z := h.fixed o (a n eq)
    rw [real_inner_comm,l.projection v,← ContinuousLinearMap.adjoint_inner_right,
      ← ρ.adj,show ρ.act (k†) u = u by
        rw [← z,← ρ.product (mem_K.mp (adj_K n.orthogonal)).1 (mem_K.mp n.orthogonal).1,
          (mem_K.mp n.orthogonal).2,ρ.one]; exact z.symm]
    exact l.pair.le
  · exact (Rep.orthogonal_weights t (Ne.symm eq) l.eigen v).ge

end QINilpotent.PaperII.Face
