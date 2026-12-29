module

public import QINilpotent.PaperII.RankFixed.Top
public import QINilpotent.PaperII.RankFixed.Positive

/-! In even ordinary degree one may take invariants after removing the horizontal sign. -/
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
    {f : Alt U (Chain L n) k} {g : Alt U (Chain L (n+1)) k}

open WallVolume WallSpectrum

namespace Data
variable (d : Data (fullGroup H.horizontal) Y α U)

include d in
theorem normalise (p : Summit (fullGroup H.horizontal) Y μ x)
    (a : X ∈ operators (Mstar (fullGroup H.horizontal) Y)) :
    Based (fullGroup H.horizontal) Y μ α X ∨ Based (fullGroup H.horizontal) Y μ α (-X) := by
  rcases p.sign a with e|e
  · exact .inl (p.based (d.chamber a) e)
  exact .inr (p.based (d.chamber a).neg (by rw [neg_apply,e,neg_neg]))

theorem change_neg (X : V →L[ℝ] V) : d.change (-X) = d.change X := by
  apply LinearMap.ext
  intro u
  change d.read (rot (-X) (d.lower u)) = d.read (rot X (d.lower u))
  rw [rot_eq,rot_eq,map_neg,neg_mul,neg_mul_neg]

include d in
theorem even_action (w : C ∈ grade e D j n) (a : X ∈ operators (Mstar (fullGroup H.horizontal) Y))
    (p : Even j) : pushChain (extend H (-X)) n C = pushChain (extend H X) n C := by
  have neg := extend_eq (Face.negation H)
  change extend H (-1) = _ at neg
  rw [← mul_neg_one X,extend_mul H (d.chamber a).full (Member.minus_one H Y α).full,neg]
  change pushChain (extend H X) _ (pushChain (Face.signed H (-1)) _ C) = _
  rw [Face.signed_action H _ (graded_iff.mp w),p.neg_one_pow,one_smul]

theorem based_iff (p : Summit (fullGroup H.horizontal) Y μ x) (even : Even j) :
    f ∈ d.cells j t n k ↔ (∀ r, f r ∈ sector H α j (t + 2*k) n) ∧
      ∀ X, Based (fullGroup H.horizontal) Y μ α X → ∀ r,
        pushChain (extend H X) n (f r) = f (d.change X ∘ r) := by
  constructor
  · exact fun a => ⟨a.1,fun X b => a.2 X b.chamber⟩
  rintro ⟨w,b⟩
  refine ⟨w,fun X m r => ?_⟩
  rcases d.normalise p m with h|h
  · exact b _ h _
  have g := b _ h r
  rwa [d.change_neg,d.even_action (w r).1 m even] at g

include d in
theorem based_line (p : Summit (fullGroup H.horizontal) Y μ x) (even : Even (j+1))
    (w : u ∈ stratum e i j) (n : u ≠ 0) (e : axis H α u = Real.exp t • u)
    (b : ∀ X, Based (fullGroup H.horizontal) Y μ α X → extend H X u = u) :
    Line H Y α (j+1) t u := by
  refine ⟨n,fun r h => H.weight w h,e,fun X a => ?_⟩
  rcases d.normalise p a with h|h
  · exact b _ h
  have neg := extend_eq (Face.negation H)
  change extend H (-1) = _ at neg
  have g := b _ h
  rw [← mul_neg_one X,extend_mul H (d.chamber a).full (Member.minus_one H Y α).full,neg,
    mul_apply_eq_comp,Face.signed_layer H _ w,even.neg_one_pow,one_smul] at g
  exact g

end Data

end QINilpotent.PaperII.RankOne
