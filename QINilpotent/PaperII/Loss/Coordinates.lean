module

public import QINilpotent.PaperII.Loss.Recover

/-! A transverse plane determines its graph and all its
parameters. Conversely every parameter vector gives a plane in the
connected orbit. -/
@[expose] public section
namespace QINilpotent.PaperII.Loss
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
    {W : Type*} [AddCommGroup W] [Module ℝ W] {j l z : W} {π : (T →ₗ[ℝ] ℝ) →ₗ[ℝ] W}
variable {d : System G T W}

noncomputable def System.plane (d : System G T W) (v : d.Parameters) :=
  push (exp (d.total v)) (d.row 0)

theorem System.in_orbit (d : System G T W) (v : d.Parameters) :
    d.plane v ∈ orbit G (d.row 0) ∧ Transverse (d.row 0) (d.plane v) := by
  have t := d.slice_le (d.portion_mem Finset.univ v)
  exact ⟨⟨_,d.closed.exp_principal (raising_le _ _ t),rfl⟩,transverse d.torus d.exposed t⟩

theorem System.graph_in_plane (d : System G T W) (v : d.Parameters) (x : V) :
    d.graph v x ∈ d.plane v :=
  ⟨_,(d.row 0).starProjection_apply_mem x,rfl⟩

theorem System.project (d : System G T W) (v : d.Parameters) (x : V) :
    (d.row 0).orthogonalProjectionOnto (d.graph v x) = (d.row 0).orthogonalProjectionOnto x := by
  change (d.row 0).orthogonalProjectionOnto (exp (d.total v) ((d.row 0).starProjection x)) = _
  have t := Chart.project d.torus d.exposed (d.slice_le (d.portion_mem Finset.univ v))
    ((d.row 0).starProjection x)
  exact t.trans (Subtype.ext (Submodule.starProjection_eq_self_iff.mpr
    ((d.row 0).starProjection_apply_mem x)))

theorem System.on_plane (d : System G T W) (v : d.Parameters) (m : x ∈ d.plane v) :
    d.graph v x = x :=
  congrArg Subtype.val ((d.in_orbit v).2.injective
    (a₁ := ⟨_,d.graph_in_plane v x⟩) (a₂ := ⟨x,m⟩) (d.project v x))

theorem System.chart_injective (d : System G T W) : Function.Injective d.plane := by
  intro v w h
  apply d.unique
  apply ContinuousLinearMap.ext
  intro x
  have t := d.graph_in_plane w x
  rw [← h] at t
  exact congrArg Subtype.val ((d.in_orbit v).2.injective
    (a₁ := ⟨_,d.graph_in_plane v x⟩) (a₂ := ⟨_,t⟩) ((d.project v x).trans (d.project w x).symm))

theorem System.coordinates (d : System G T W) :
    (F ∈ orbit G (d.row 0) ∧ Transverse (d.row 0) F) ↔ ∃! v, d.plane v = F := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨v,e⟩ := d.represent a h
    exact ⟨v,e,fun w b => d.chart_injective (b.trans e.symm)⟩
  rintro ⟨v,rfl,_⟩
  exact d.in_orbit v

end QINilpotent.PaperII.Loss
