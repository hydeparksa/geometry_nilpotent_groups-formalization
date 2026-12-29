module

public import QINilpotent.PaperII.RankFixed.Inserted

/-! Bounds on the ordinary degree and the unique constant term. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering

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
    {m l : ℕ} {ξ : L →L[ℝ] ℝ}

omit [FiniteDimensional ℝ V] in
theorem grade_bound (H : Stratified e D i c) (a : C ∈ grade e D j n) (p : n * (c+1) < j) :
    C = 0 := by
  apply ContinuousLinearMap.ext
  intro b
  have z : project H n j b = 0 := by
    apply tuple_ext H
    intro m v hv
    rw [hv.value H,ite_eq_right ((lt_of_le_of_lt hv.bound p).ne)]
    rfl
  rw [← project_eval H (graded_iff.mp a),z,map_zero]
  rfl

namespace Data
variable (d : Data (fullGroup H.horizontal) Y α U)

theorem support (p : j < n ∨ n*(c+1) < j) : d.cells j t n k = ⊥ := by
  apply bot_unique
  intro f h
  apply (Submodule.mem_bot ℝ).mpr
  apply AlternatingMap.ext
  intro r
  change f r = 0
  rcases p with p|p
  · exact by_contra fun a => p.not_ge (Euler.weight_lower H (graded_iff.mp (h.1 r).1) a)
  exact grade_bound H (h.1 r).1 p

theorem zero_only (p : k ≠ 0) : d.cells 0 0 0 k = ⊥ := by
  apply bot_unique
  intro f h
  apply (Submodule.mem_bot ℝ).mpr
  apply AlternatingMap.ext
  intro r
  have a := eigen.mp (h.1 r).2
  rw [fixed_chain.mp (empty_fixed (axis H α) (show f r ∈ ⊤ from Submodule.mem_top))] at a
  change f r = 0
  by_contra n
  have t := smul_left_injective ℝ (M := Chain L 0) n ((one_smul ℝ (f r)).trans a)
  exact (Real.one_lt_exp_iff.mpr (by positivity)).ne t

theorem origin : d.cells 0 0 0 0 = ⊤ := by
  apply top_unique
  intro f _
  have h (A : L →L[ℝ] L) (r) : pushChain A _ (f r) = f r :=
    fixed_chain.mp (empty_fixed A Submodule.mem_top)
  constructor
  · intro r
    constructor
    · intro a _
      rw [h,pow_zero,one_smul]
    simp only [Nat.cast_zero,mul_zero,add_zero]
    exact empty_fixed _ Submodule.mem_top
  intro X hx r
  exact (h _ _).trans (congrArg f (Subsingleton.elim _ _))

theorem origin_rank : finrank ℝ (d.cells 0 0 0 0) = 1 := by
  let l : Chain L 0 ≃ₗ[ℝ] Alt U (Chain L 0) 0 :=
    AlternatingMap.constLinearEquivOfIsEmpty
  rw [d.origin,finrank_top,← l.finrank_eq,Euler.chain_finrank,Nat.choose_zero_right]

end Data

end QINilpotent.PaperII.RankOne
