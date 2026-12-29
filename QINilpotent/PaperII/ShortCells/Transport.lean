module

public import QINilpotent.PaperII.ShortCells.Cycles
public import QINilpotent.PaperII.ShortCells.Cartan

/-! The natural projection to homology and its equivariant section preserve total root height on every homogeneous tuple. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering RankOne
open RankOne.Data (label)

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
    {C : Chain L n}
    {f : Alt U (Chain L n) k} {g : Alt U (Chain L (n+1)) k}

namespace Parameters
variable (d : Parameters (fullGroup H.horizontal) Y α U)
variable (l : Generated (fullGroup H.horizontal) Y μ) (h : Words e i c σ q)
    (b : Bridge H (representation d.polar h n j) n j)
include l
variable [FiniteDimensional ℝ U]

theorem projected (a : g ∈ d.closedMaps j t n k) :
    b.proj.compAlternatingMap g ∈
      d.space (representation d.polar h n j) (label μ α j t) k := by
  constructor
  · intro y r hy
    rw [LinearMap.compAlternatingMap_apply]
    apply (d.class_weight l h).mpr
    rw [← b.natural _ d.axis_mem _ (d.cycle_at a r)]
    have z := eigen.mp (a.1.1 y r hy).2
    unfold axis at z
    rw [z,map_smul]
  intro X hx r
  have m := (mem_K.mp (mem_Mstar.mp hx).1.orthogonal).1
  exact (b.natural X m _ (d.cycle_at a r)).symm.trans (congrArg b.proj (a.1.2 X hx r))

omit [FiniteDimensional ℝ U] in
theorem lifted {F : Alt U (classes H q n j) k}
    (a : F ∈ d.space (representation d.polar h n j) (label μ α j t) k) :
    b.repr.compAlternatingMap F ∈ d.closedMaps j t n k := by
  refine d.closed_of ⟨?_,?_⟩ (fun r => (b.cycle (F r)).1)
  · intro y r hy
    refine ⟨graded_iff.mpr (b.cycle (F r)).2,eigen.mpr ?_⟩
    rw [axis,LinearMap.compAlternatingMap_apply,← b.act _ d.axis_mem,
      (d.class_weight l h).mp (a.1 y r hy),map_smul]
  intro X hx r
  have m := (mem_K.mp (mem_Mstar.mp hx).1.orthogonal).1
  exact (b.act _ m (F r)).symm.trans (congrArg b.repr (a.2 X hx r))

theorem image : (d.closedMaps j t n k).map (LinearMap.compAlternatingMapₗ ℝ b.proj) =
    d.space (representation d.polar h n j) (label μ α j t) k := by
  apply le_antisymm
  · rintro _ ⟨g,hg,rfl⟩
    exact d.projected l h b hg
  intro F a
  exact ⟨_,d.lifted l h b a,AlternatingMap.ext fun r => b.section_eq _⟩


end Parameters

end QINilpotent.PaperII.Short
