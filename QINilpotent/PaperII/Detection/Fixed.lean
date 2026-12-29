module

public import QINilpotent.PaperII.Detection.Domination

/-! The point of least norm in the closed convex hull of an
orthogonal orbit is fixed. Averaging a dominating vector yields one
fixed vector which bounds all the non-negative coefficients at once. -/
@[expose] public section
namespace QINilpotent.PaperII.Detection
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Homology
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    {G H : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}

def Fixed (ρ : Rep G W) (H : Subgroup (V ≃ₗ[ℝ] V)) (v : W) : Prop :=
  ∀ ⦃k⦄, k ∈ operators (K H) → ρ.act k v = v

noncomputable def compactOrbit (ρ : Rep G W) (H : Subgroup (V ≃ₗ[ℝ] V)) (v : W) :=
  (fun k => ρ.act k v) '' operators (K H)

variable (ρ : Rep G W)

theorem mem_orbit (v : W) (H : Subgroup (V ≃ₗ[ℝ] V)) : v ∈ compactOrbit ρ H v :=
  ⟨1,one_mem _,by simp [ρ.one]⟩

theorem fixed_average (i : Intermediate G H) (y : W) :
    ∃ u, Fixed ρ H u ∧ ∀ (f : Dual ℝ W) (r : ℝ),
      (∀ k ∈ operators (K H), r ≤ f (ρ.act k y)) → r ≤ f u := by
  have inc : operators (K H) ⊆ operators G := Set.image_mono ((K_le H).trans i.upper)
  let S := compactOrbit ρ H y
  let C := closedConvexHull ℝ S
  have cv : Convex ℝ C := convex_closedConvexHull
  have cl : IsClosed C := isClosed_closedConvexHull
  have ne : C.Nonempty := ⟨y,subset_closedConvexHull (mem_orbit ρ y H)⟩
  obtain ⟨u,hu,min⟩ := exists_norm_eq_iInf_of_complete_convex ne cl.isComplete cv 0
  refine ⟨u,?_,?_⟩
  · intro k hk
    have d : ρ.act k u ∈ C := by
      have sub : S ⊆ ρ.act k ⁻¹' C := by
        rintro _ ⟨l,hl,rfl⟩
        exact subset_closedConvexHull (s := S)
          ⟨k*l,operators_mul hk hl,ρ.product (inc hk) (inc hl) y⟩
      exact closedConvexHull_min sub (cv.linear_preimage (ρ.act k).toLinearMap)
        (cl.preimage (ρ.act k).continuous) hu
    have h := (norm_eq_iInf_iff_real_inner_le_zero cv hu).mp min _ d
    rw [zero_sub,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq,
      real_inner_comm] at h
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    refine le_antisymm ?_ (sq_nonneg _)
    rw [norm_sub_sq_real,ρ.norm ((Set.image_mono i.orthogonal.upper) hk) u]
    linarith
  · intro f r h
    have sub : S ⊆ {w | r ≤ f w} := by
      rintro _ ⟨k,hk,rfl⟩
      exact h k hk
    exact closedConvexHull_min sub (convex_halfSpace_ge f.isLinear r)
      (isClosed_le continuous_const f.continuous_of_finiteDimensional) hu

theorem fixed_dominating (i : Intermediate G H) (w : W) :
    ∃ u, Fixed ρ H u ∧ ∀ f : Dual ℝ W, (∀ k ∈ operators (K H), 0 ≤ f (ρ.act k w)) →
      f w ≤ f u := by
  obtain ⟨y,h⟩ := dominating (compactOrbit ρ H w)
  obtain ⟨u,fix,avg⟩ := fixed_average ρ i y
  have inc : operators (K H) ⊆ operators G := Set.image_mono ((K_le H).trans i.upper)
  refine ⟨‖w‖ • u,fun k hk => by rw [map_smul,fix hk],?_⟩
  intro f p
  rw [map_smul]
  apply avg (‖w‖ • f) (f w)
  intro k hk
  let g := f.comp (ρ.act k).toLinearMap
  have a : ∀ z ∈ compactOrbit ρ H w, 0 ≤ g z := by
    rintro _ ⟨l,hl,rfl⟩
    change 0 ≤ f (ρ.act k (ρ.act l w))
    rw [← ρ.product (inc hk) (inc hl)]
    exact p _ (operators_mul hk hl)
  have b : ρ.act (k†) w ∈ compactOrbit ρ H w := ⟨_,adj_K hk,rfl⟩
  have d := h g a _ (Submodule.subset_span b)
  change f (ρ.act k (ρ.act (k†) w)) ≤ ‖ρ.act (k†) w‖ * f (ρ.act k y) at d
  rw [← ρ.product (inc hk) (inc (adj_K hk)),K_mul_adj hk,ρ.one,
    ρ.norm ((Set.image_mono i.orthogonal.upper) (adj_K hk))] at d
  exact d

end QINilpotent.PaperII.Detection
