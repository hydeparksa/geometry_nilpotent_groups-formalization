module

public import QINilpotent.PaperII.Roots.Representatives

/-! Chamber stabilisation agrees with preservation of the raising space.
The sign of every transported root can be tested at just one regular point. -/
@[expose] public section
namespace QINilpotent.PaperII.Roots
open Module Filter Topology Set Metric Variation Adapted MatrixGroup
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}

def chamber (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) : Set T :=
  {H | ∀ α ∈ roots G T, 0 < α D * α H}

theorem Regular.mem (r : Regular G D) : D ∈ chamber G D :=
  fun _ a => mul_self_pos.mpr (r _ a)

theorem Torus.open_chamber (t : Torus G T) (hg : ClosedGroup G) (D : T) :
    IsOpen (chamber G D) := by
  have f : (roots G T).Finite := (t.finite_adjoint hg).subset (fun _ x => x.1)
  have e : chamber G D = ⋂ α ∈ roots G T, {H | 0 < α D * α H} := by
    ext H
    simp only [chamber,mem_ofPred_eq,mem_iInter]
  rw [e]
  exact f.isOpen_biInter fun α _ => isOpen_lt continuous_const
    (continuous_const.mul α.continuous_of_finiteDimensional)

theorem Normalises.of_chamber (h : Normalises G T A) (hg : ClosedGroup G)
    (c : h.onT D ∈ chamber G D) : A ∈ operators (Mstar G D) := by
  refine mem_Mstar.mpr ⟨h,?_⟩
  intro X x
  induction x using raising_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add X Y _ _ u v => rw [map_add]; exact Submodule.add_mem _ u v
  | mem α d X x =>
    by_cases z : X = 0
    · rw [z,map_zero]; exact Submodule.zero_mem _
    have a : α ∈ roots G T :=
      ⟨mem_adjointWeights.mpr ⟨X,x,z⟩,fun e => by rw [e,LinearMap.zero_apply] at d; exact lt_irrefl _ d⟩
    have e := c _ (h.permutes hg a)
    rw [twist_onT] at e
    exact mem_raising (pos_of_mul_pos_left e d.le) (h.root hg x)

theorem Normalises.maps_chamber (h : Normalises G T A) (t : Torus G T) (hg : ClosedGroup G)
    (r : Regular G D) (k : Keeps (raising G D) A) :
    MapsTo h.onT (chamber G D) (chamber G D) := by
  intro H w α a
  have b := h.adjoint.permutes hg a
  have e := h.adjoint.sign t hg (k.adjoint h.orthogonal) a
  have u := w _ b
  rw [h.adj_twist] at e
  rw [h.adj_twist,h.adj_twist] at u
  rcases mul_pos_iff.mp u with v|v
  · exact mul_pos (e.mp v.1) v.2
  · exact mul_pos_of_neg_of_neg ((r _ a).lt_or_gt.resolve_right
      (fun l => v.1.not_ge (e.mpr l).le)) v.2

theorem Normalises.chamber_iff (h : Normalises G T A) (t : Torus G T) (hg : ClosedGroup G)
    (r : Regular G D) :
    A ∈ operators (Mstar G D) ↔ h.onT '' chamber G D = chamber G D := by
  constructor
  · intro a
    have k := (mem_Mstar.mp a).2
    refine Subset.antisymm (h.maps_chamber t hg r k).image_subset ?_
    intro H w
    exact ⟨_,h.adjoint.maps_chamber t hg r (k.adjoint h.orthogonal) w,h.onT.apply_symm_apply H⟩
  · intro e
    exact h.of_chamber hg (e ▸ mem_image_of_mem h.onT r.mem)

end QINilpotent.PaperII.Roots
