module

public import QINilpotent.PaperII.FaceOrbit.Cover

/-! Projection onto a row of least positive height gives a
linear graph. There is no lower term in the triangular formula. -/
@[expose] public section
namespace QINilpotent.PaperII.FirstRow
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Loss FaceOrbit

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
variable {d : System G T W} {u : d.indices}

noncomputable def restriction (d : System G T W) (j : W) :
    (V →L[ℝ] V) →ₗ[ℝ] (d.row 0 →L[ℝ] d.row j) where
  toFun X := (d.row j).orthogonalProjectionOnto.comp (X.comp (d.row 0).subtypeL)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

noncomputable def maps (d : System G T W) (j : W) :=
  (d.band j).map (restriction d j)

theorem value (m : X ∈ d.band j) (v : d.row 0) : (restriction d j X v).val = X v :=
  Submodule.starProjection_eq_self_iff.mpr (d.first_row m v.property)

def First (d : System G T W) (u : d.indices) :=
  ∀ a : d.indices, d.height u.val ≤ d.height a.val

theorem no_lower (f : First d u) (v : d.Parameters) :
    d.below (d.height u.val) v = 0 := by
  rw [System.below,d.portion_apply]
  exact Finset.sum_eq_zero fun a m => ((f a).not_gt (Finset.mem_filter.mp m).2).elim

theorem projection (f : First d u) (v : d.Parameters) (x : V)
    (m : x ∈ d.row 0) :
    (d.row u.val).starProjection (exp (d.total v) x) = (v u).val x := by
  rw [d.short_tri v u m,no_lower f v,exp_zero,show (1 : V →L[ℝ] V) x = x from rfl,
    (Submodule.starProjection_apply_eq_zero_iff _).mpr
      (d.orthogonal (d.index.mp u.property).1.symm m),add_zero]

theorem charts (f : First d u) : GraphLimit.Charts G (maps d u.val) := by
  intro A a t
  have b := Generic.trans (L := (d.row 0).subtypeL) (A := A) (Generic.passes.mpr t.1)
  change Orbit.Transverse _ (push A (LinearMap.range (d.row 0).subtype)) at b
  rw [Submodule.range_subtype] at b
  obtain ⟨v,e⟩ := (d.coordinates.mp ⟨⟨A,a,rfl⟩,b⟩).exists
  refine ⟨_,⟨_,d.part_le _ (v u).property,rfl⟩,?_⟩
  intro y
  have m : A y.val ∈ d.plane v := by rw [e]; exact ⟨_,y.property,rfl⟩
  apply Subtype.ext
  rw [value (d.part_le _ (v u).property)]
  have p := projection f v _ ((d.row 0).starProjection_apply_mem (A y.val))
  change (d.row u.val).starProjection (d.graph v (A y.val)) = _ at p
  rw [d.on_plane v m] at p
  exact p

end QINilpotent.PaperII.FirstRow
