module

public import QINilpotent.PaperII.LastCut.Turn

/-! Odd loss turns the quarter-turn into a complex structure on the last neutral space. Its conjugacy sign is the long character. -/
@[expose] public section
namespace QINilpotent.PaperII.LastCut
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open WallSpectrum DoubleWall Edge WallVolume WallClass

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {b : Volume H μ α 2}
    {U R₀ : V →L[ℝ] V}

namespace Last
variable (d : Last H Y μ α b n)
include d

theorem scalar (m : Proportional (fullGroup H.horizontal) Y μ α X U r)
    (sq : r * r = 1) (hu : u ∈ zeroPart H μ α (cut n)) :
    extend H X u = r • extend H U u := by
  rw [d.neutral] at hu
  refine Submodule.span_induction (p := fun v _ => extend H X v = r • extend H U v)
    ?_ ?_ ?_ ?_ hu
  · intro y hy
    rw [m.word d.toActivePair d.setting.node (show WallWord _ _ _ _ n (2*n+1) y from hy),
      pow_succ,pow_mul,pow_two,sq,one_pow,one_mul]
  · rw [map_zero,map_zero,smul_zero]
  · intro y z _ _ hy hz
    rw [map_add,map_add,hy,hz,smul_add]
  · intro s y _ hy
    rw [map_smul,map_smul,hy,smul_comm]

variable (t : Turn (fullGroup H.horizontal) Y μ α U)
include t

theorem square (hu : u ∈ zeroPart H μ α (cut n)) :
    extend H U (extend H U u) = -u := by
  have e := d.scalar t.sq (by norm_num) hu
  rw [extend_mul H t.full t.full,extend_one,neg_one_smul] at e
  exact e

theorem conjugate (χ : LongCharacter d.next)
    (m : Based (fullGroup H.horizontal) Y μ α X) (hu : u ∈ zeroPart H μ α (cut n)) :
    extend H X (extend H U u) = m.orient d.next • extend H U (extend H X u) := by
  have e := d.scalar (t.conj X m _ (χ.2 X m)) (m.orient_sq d.toActivePair d.next) hu
  rw [extend_mul H m.full t.full,extend_mul H t.full m.full] at e
  exact e

theorem even_rank : Even (finrank ℝ (zeroPart H μ α (cut n))) := by
  let J := (extend H U).toLinearMap.restrict (t.neutral d.next)
  have he : J * J = -1 := LinearMap.ext fun v => Subtype.ext (d.square t v.property)
  have w := congrArg LinearMap.det he
  rw [map_mul,det_minus_id] at w
  rcases Nat.even_or_odd (finrank ℝ (zeroPart H μ α (cut n))) with h|h
  · exact h
  rw [h.neg_one_pow] at w
  exact (not_lt_of_ge (mul_self_nonneg (LinearMap.det J)) (w.trans_lt neg_one_lt_zero)).elim

end Last

end QINilpotent.PaperII.LastCut
