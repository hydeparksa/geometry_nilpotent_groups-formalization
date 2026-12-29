module

public import QINilpotent.PaperII.WallVolume.Factor

/-! The determinant character of the positive volume, computed on the invariant subspace. -/
@[expose] public section
namespace QINilpotent.PaperII.WallVolume
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open WallSpectrum DoubleWall

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {U R₀ : V →L[ℝ] V}

namespace Member

noncomputable def onPositive (m : Member (fullGroup H.horizontal) Y α X)
    (d : Setting H Y μ α θ) : Module.End ℝ (positivePart H μ α θ) :=
  (extend H X).toLinearMap.restrict (m.positive d)

noncomputable def orient (m : Member (fullGroup H.horizontal) Y α X)
    (d : Setting H Y μ α θ) : ℝ := LinearMap.det (m.onPositive d)

theorem orient_mul (m : Member (fullGroup H.horizontal) Y α X)
    (b : Member (fullGroup H.horizontal) Y α U) (d : Setting H Y μ α θ) :
    (m.mul b).orient d = m.orient d * b.orient d := by
  have eq : (m.mul b).onPositive d = m.onPositive d ∘ₗ b.onPositive d := by
    refine LinearMap.ext fun u => Subtype.ext ?_
    change extend H (X * U) u.val = extend H X (extend H U u.val)
    rw [extend_mul H m.full b.full]
    rfl
  unfold orient
  rw [eq,LinearMap.det_comp]

theorem orient_one (m : Member (fullGroup H.horizontal) Y α 1)
    (d : Setting H Y μ α θ) : m.orient d = 1 := by
  have eq : m.onPositive d = LinearMap.id := by
    refine LinearMap.ext fun u => Subtype.ext ?_
    change extend H 1 u.val = u.val
    rw [extend_one]
    rfl
  unfold orient
  rw [eq,LinearMap.det_id]

theorem character (m : Member (fullGroup H.horizontal) Y α X)
    (d : Setting H Y μ α θ) (b : Volume H μ α θ) (C : Chain L n) :
    pushChain (extend H X) _ (pile n b.vectors C) =
      m.orient d • pile n b.vectors (pushChain (extend H X) _ C) :=
  pile_action b.basis (positivePart H μ α θ).subtype _ (m.onPositive d) (fun _ => rfl) _

end Member

end QINilpotent.PaperII.WallVolume
