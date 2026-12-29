module

public import QINilpotent.PaperII.WallClass.Contraction
public import QINilpotent.PaperII.DoubleWall.Squares

/-! The sum of the squares of the short lowerings is fixed once the top sign is removed. -/
@[expose] public section
namespace QINilpotent.PaperII.WallClass
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open WallSpectrum DoubleWall Edge WallVolume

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

noncomputable def twice (M : Subgroup (V ≃ₗ[ℝ] V)) (α : T →ₗ[ℝ] ℝ) (x : V) :
    rootSpace M T (-α) →ₗ[ℝ] rootSpace M T (-α) →ₗ[ℝ] V where
  toFun X := {
    toFun := fun Y => X.val (Y.val x)
    map_add' := by intro Y Z; exact map_add X.val (Y.val x) (Z.val x)
    map_smul' := by intro t Y; exact map_smul X.val t (Y.val x) }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem square_vector (d : ActivePair M Y μ α) :
    ∃ v ∈ hSpace T (μ - (2:ℝ) • α), v ≠ 0 ∧ ∀ X, Based M Y μ α X → X v = v := by
  obtain ⟨x,hx,nx⟩ := mem_weights.mp d.highest.occurs
  let f := parameterFrame M d.ne
  let U := fun j => (f.e j).val
  have pos : 0 < finrank ℝ (rootSpace M T (-α)) :=
    Submodule.one_le_finrank_iff.mpr d.short.2
  have : Nonempty (Fin (finrank ℝ (rootSpace M T (-α)))) := ⟨⟨0,pos⟩⟩
  have unit : ∀ j, UnitLowering M α (U j) := fun j => ⟨(f.e j).property, f.unit j⟩
  refine ⟨∑ j, U j (U j x),?_,d.sum_ne_zero U unit hx nx,?_⟩
  · apply Submodule.sum_mem
    intro j _
    rw [two_smul,← sub_sub,sub_eq_add_neg,sub_eq_add_neg]
    exact root_shift (unit j).1 (root_shift (unit j).1 hx)
  intro X m
  rw [map_sum]
  have h := contraction (rootAction_orthogonal d.closed m.normal m.root d.ne) (twice M α x)
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun j _ => ?_
  change X (U j (U j x)) = rot X (U j) (rot X (U j) x)
  rw [← rot_apply m.normal.orthogonal,← rot_apply m.normal.orthogonal,m.top x hx]

end QINilpotent.PaperII.WallClass
