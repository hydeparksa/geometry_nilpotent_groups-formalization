module

public import QINilpotent.PaperII.HighestGraph.Strata
public import QINilpotent.PaperII.HighestGraph.Tangent

/-! The highest-vector comparison supplies the actual generating map and all infinitesimal compatibilities required in §13. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}
    {C : Chain L n} {l m : ℕ} {a₁ a₂ a₃ : U}
    {I : Type*} [Fintype I] {b : OrthonormalBasis I ℝ U}
    {J : Type*} [LieRing J] [LieAlgebra ℝ J] {P : PeriodicModel.Pair ℝ J}
    {b₀ : J}
namespace Frame
variable (f : Frame P U r) (d : Data (fullGroup H.horizontal) Y α U)
    (h : Summit (fullGroup H.horizontal) Y μ x) (g : μ (coroot α) = r)

noncomputable def input : P.P →ₗ[ℝ] L := i.comp (f.equiv d h g).symm.toLinearMap

theorem input_eq (z : P.P) (y : V) (m : (f.equiv d h g y).val = z.val) :
    f.input d h g z = i y := by
  change i ((f.equiv d h g).symm z) = i y
  rw [← (show f.equiv d h g y = z from Subtype.ext m),LinearEquiv.symm_apply_apply]

theorem input_top : f.input d h g ⟨f.p,f.highest⟩ = i x :=
  f.input_eq d h g _ _ (f.top d h g)

theorem input_range : (f.input d h g).range = i.range := by
  rw [input,LinearMap.range_comp,LinearMap.range_eq_top.mpr (f.equiv d h g).symm.surjective,
    Submodule.map_top]

theorem spans :
    let _ := ExpChart.lieRing H.smooth
    let _ := ExpChart.lieAlgebra H.smooth
    LieSubalgebra.lieSpan ℝ L (Set.range (f.input d h g)) = ⊤ := by
  intro chart algebra
  rw [show Set.range (f.input d h g) = Set.range i from
    congrArg (fun S : Submodule ℝ L => (S : Set L)) (f.input_range d h g)]
  exact generated H

theorem compatible :
    let _ := ExpChart.lieRing H.smooth
    let _ := ExpChart.lieAlgebra H.smooth
    RealLayers.Compatible (f.input d h g) := by
  intro chart algebra a k
  obtain ⟨W,ng,ip,fd,⟨m⟩⟩ := model_exists d.polar
  obtain ⟨X,p,w⟩ := f.realised d h g k
  obtain ⟨B,r,_⟩ := derivation m p
  refine ⟨B,fun z => ?_⟩
  let y := (f.equiv d h g).symm z
  change _ = B (i y)
  rw [r]
  apply f.input_eq
  rw [w,show f.equiv d h g y = z from LinearEquiv.apply_symm_apply _ _]

end Frame

end QINilpotent.PaperII.RankOne
