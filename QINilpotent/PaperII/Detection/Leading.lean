module

public import QINilpotent.PaperII.Detection.Conjugation

/-! A highest component occurring in a vector. It suffices to
maximise over weights which pair non-trivially with the vector. -/
@[expose] public section
namespace QINilpotent.PaperII.Detection
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Homology
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    {G H : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {ρ : Rep G W} {v w : W} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ}
    {u z : W}

structure Leading (ρ : Rep G W) (D : T) (μ : T →ₗ[ℝ] ℝ) (u w : W) : Prop where
  ne : w ≠ 0
  eigen : w ∈ weight (ρ.axis T) μ
  projection : ∀ ⦃z⦄, z ∈ weight (ρ.axis T) μ → ⟪z,w⟫ = ⟪z,u⟫
  above : ∀ ⦃ν z⦄, z ∈ weight (ρ.axis T) ν → μ D < ν D → ⟪z,u⟫ = 0

def support (ρ : Rep G W) (T : Submodule ℝ (V →L[ℝ] V)) (u : W) : Set (T →ₗ[ℝ] ℝ) :=
  {μ | ∃ z ∈ weight (ρ.axis T) μ, ⟪z,u⟫ ≠ 0}

theorem support_subset : support ρ T u ⊆ weights (ρ.axis T) := by
  rintro μ ⟨z,h,t⟩
  exact mem_weights.mpr ⟨z,h,by rintro rfl; exact t (inner_zero_left _)⟩

theorem support_nonempty (ρ : Rep G W) (t : Torus G T) (hg : ClosedGroup G) (a : u ≠ 0) :
    (support ρ T u).Nonempty := by
  by_contra f
  have b : u ∈ ⨆ μ, weight (ρ.axis T) μ := by rw [(ρ.diagonal hg t).2]; trivial
  apply a
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  refine Submodule.iSup_induction _ (motive := fun z => ⟪z,u⟫ = 0) b
    (fun μ z h => ?_) (inner_zero_left _) (fun x y h k => by rw [inner_add_left,h,k,add_zero])
  exact by_contra fun m => f ⟨μ,z,h,m⟩

theorem leading_exists (ρ : Rep G W) (t : Torus G T) (hg : ClosedGroup G)
    (a : u ≠ 0) (D : T) : ∃ μ w, Leading ρ D μ u w := by
  classical
  have f := (weight_finite (ρ.diagonal hg t).1).subset (support_subset (u := u))
  obtain ⟨μ,m,b⟩ := f.toFinset.exists_max_image (fun ν => ν D)
    (by simpa using support_nonempty ρ t hg a)
  let E := weight (ρ.axis T) μ
  let w := E.orthogonalProjectionOnto u
  refine ⟨μ,w.val,?_,w.property,?_,?_⟩
  · intro h
    obtain ⟨z,c,d⟩ := f.mem_toFinset.mp m
    exact d ((Submodule.mem_orthogonal E u).mp
      (Submodule.orthogonalProjectionOnto_eq_zero_iff.mp (Subtype.ext h)) z c)
  · intro z c
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (⟨z,c⟩ : E) u
  · intro ν z c d
    exact by_contra fun l => d.not_ge (b ν (f.mem_toFinset.mpr ⟨z,c,l⟩))

theorem Leading.pair (h : Leading ρ D μ u w) : 0 < ⟪w,u⟫ := by
  rw [← h.projection h.eigen,real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr h.ne)

end QINilpotent.PaperII.Detection
