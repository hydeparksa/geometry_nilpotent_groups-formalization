module

public import QINilpotent.PaperII.Detection.Leading

/-! The raising equation follows by pairing against the image of
the highest component. This comparison also works for a single root. -/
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

theorem vector_deriv (ρ : Rep G W) (X : V →L[ℝ] V) (u : W) :
    HasDerivAt (fun s => ρ.act (flow X s) u) (ρ.d X u) 0 :=
  (ContinuousLinearMap.apply ℝ W u).hasFDerivAt.comp_hasDerivAt 0 (ρ.at_zero X)

theorem kills_of_constant (h : ∀ s, ρ.act (flow X s) u = u) : ρ.d X u = 0 := by
  have d := vector_deriv ρ X u
  simp_rw [h] at d
  exact d.unique (hasDerivAt_const _ _)

theorem Fixed.skew (f : Fixed ρ H u) (hg : ClosedGroup G) (i : Intermediate G H)
    (x : X ∈ alg (K G)) : ρ.d X u = 0 :=
  kills_of_constant fun s => f (i.orthogonal.includes (hg.closed_K.line_principal x s))

theorem Fixed.transpose (f : Fixed ρ H u) (hg : ClosedGroup G)
    (p : PolarGroup G) (i : Intermediate G H) (x : X ∈ alg G) :
    ρ.d X u = ρ.d (X†) u := by
  have m : X-X† ∈ alg (K G) :=
    hg.skew_iff.mpr ⟨(alg G).sub_mem x (adj_alg hg p x),by
      rw [map_sub,ContinuousLinearMap.adjoint_adjoint,neg_sub]⟩
  have k := f.skew hg i m
  rw [map_sub] at k
  exact sub_eq_zero.mp k

theorem Leading.image_pair (h : Leading ρ D μ u w) (t : Torus G T) (hg : ClosedGroup G)
    (p : PolarGroup G) (x : X ∈ rootSpace G T α) :
    ⟪ρ.d X w,ρ.d X w⟫ = ⟪ρ.d X w,ρ.d X u⟫ := by
  have b := Rep.shift t hg (t.adj_root hg p x) (Rep.shift t hg x h.eigen)
  rw [add_neg_cancel_right] at b
  rw [← ContinuousLinearMap.adjoint_inner_left,← ρ.d_adj,h.projection b,
    ρ.d_adj,ContinuousLinearMap.adjoint_inner_left]

theorem Leading.killed (h : Leading ρ D μ u w) (t : Torus G T) (hg : ClosedGroup G)
    (p : PolarGroup G) (x : X ∈ rootSpace G T α) (m : ρ.d X u = 0) : ρ.d X w = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [h.image_pair t hg p x,m,inner_zero_right]

theorem Leading.raised (h : Leading ρ D μ u w) (t : Torus G T) (hg : ClosedGroup G)
    (p : PolarGroup G) (x : X ∈ rootSpace G T α) (a : 0 < α D)
    (m : ρ.d X u = ρ.d (X†) u) : ρ.d X w = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [h.image_pair t hg p x,m,ρ.d_adj,ContinuousLinearMap.adjoint_inner_right]
  exact h.above (Rep.shift t hg x (Rep.shift t hg x h.eigen))
    (by rw [LinearMap.add_apply,LinearMap.add_apply]; linarith)

end QINilpotent.PaperII.Detection
