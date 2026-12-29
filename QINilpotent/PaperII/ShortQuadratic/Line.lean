module

public import QINilpotent.PaperII.ShortQuadratic.Squares

/-! An injective endomorphism of the finite-dimensional lowering space is onto. The square sum and its highest bracket have the asserted coroot weights. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering RankOne
open WallVolume WallSpectrum

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}
    {C : Chain L n}
    {f : Alt U (Chain L n) k} {g : Alt U (Chain L (n+1)) k}

namespace Quadratic
variable (d : Parameters (fullGroup H.horizontal) Y α U)
    (p : Summit (fullGroup H.horizontal) Y μ x)


theorem onto (h : 2 < μ (coroot α)) : Function.Surjective (total d μ) := by
  apply LinearMap.surjective_of_injective
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro X z
  have t := congrArg (fun y : rootSpace (fullGroup H.horizontal) T (-α) => frob X.val y.val) z
  change frob X.val (total d μ X).val = frob X.val 0 at t
  rw [total_apply,map_sum,map_zero] at t
  have eq := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => (positive d h X.property (member d j)).1)).mp t
  let f := parameterFrame (fullGroup H.horizontal) d.ne
  have e (j) : f.dot (f.e j) X = 0 :=
    (positive d h X.property (member d j)).2 (eq j (Finset.mem_univ _))
  have a := f.total X
  simp only [e,zero_smul,Finset.sum_const_zero] at a
  exact a.symm

include p in
theorem eigen : axis H α (e.ad (i x) (i (squares d x))) =
    Real.exp (2 * μ (coroot α) - 4) • e.ad (i x) (i (squares d x)) := by
  have a : (coroot α).val (squares d x) = (μ (coroot α) - 4) • squares d x := by
    rw [mem_hSpace.mp (weight d p),LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
      coroot_value d.ne]
    norm_num
  have m := extend_lift H (subset_closure d.axis_mem)
  rw [d.axis_bracket]
  have g (y : V) : axis H α (i y) = i (flow (coroot α).val 1 y) := m.first y
  rw [g,g,flow_eigen (mem_hSpace.mp p.top (coroot α)),flow_eigen a,
    one_mul,one_mul,map_smul,map_smul,map_smul,smul_apply,map_smul,smul_smul,
    ← Real.exp_add,show μ (coroot α) + (μ (coroot α) - 4) = 2 * μ (coroot α) - 4 by ring]

include p in
theorem zero (bad : ¬ positiveTest H (fullGroup H.horizontal)) (h : 2 < μ (coroot α)) :
    e.ad (i x) (i (squares d x)) = 0 := by
  by_contra n
  apply bad (fixed_test p d.single (show Even (1+1) from ⟨1,rfl⟩)
    (mem_next_stratum x (mem_first_stratum _ _ _)) n (eigen d p) (by linarith) ?_)
  intro X a
  rw [a.toMember.ad,a.toMember.first,a.top x p.top,fixed d p a]

end Quadratic

end QINilpotent.PaperII.Short
