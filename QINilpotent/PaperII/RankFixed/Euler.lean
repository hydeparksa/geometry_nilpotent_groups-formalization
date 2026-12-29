module

public import QINilpotent.PaperII.RankFixed.Signs

/-! Paper II §14, split:euler. The signed dimensions use the two graded exterior powers with the full chamber action. -/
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

open MeasureTheory Measure
variable [FiniteDimensional ℝ U] [MeasurableSpace G] [BorelSpace G] (vol : Measure G)
    [IsHaarMeasure vol] [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]

namespace Data
variable (d : Data (fullGroup H.horizontal) Y α U)

/-- The coefficient of ordinary degree j and total loss l. The Koszul degree
k contributes the equivariant alternating maps into the CE weight of loss l-k.
For even j the fixed spaces agree with those for the sign-normalised group
by based_iff. -/
noncomputable def eulerCoeff (μ : T →ₗ[ℝ] ℝ) (j l : ℕ) :=
  d.coefficient j (j * μ (coroot α) - 2*l)

include vol in
theorem split_euler (g : Generated (fullGroup H.horizontal) Y μ)
    (hi : Adapted.Irreducible (fullGroup H.horizontal))
    (nz : ∃ x y z, H.tensor.T x y z ≠ 0)
    (p : 0 < j * μ (coroot α) - 2*l) (a : d.eulerCoeff μ j l ≠ 0) : globalAffinity D := by
  have b : 0 < j := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_mul,zero_sub] at p
    exact (neg_nonpos.mpr (by positivity)) |>.not_gt p
  exact global_of_tests vol d.polar hi nz (.inr (d.euler g p b a))

omit [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [SecondCountableTopology G] in
include d in
theorem fixed_test (p : Summit (fullGroup H.horizontal) Y μ x) (even : Even (j+1))
    (w : u ∈ stratum e i j) (n : u ≠ 0) (e : axis H α u = Real.exp t • u) (ht : 0 < t)
    (b : ∀ X, Based (fullGroup H.horizontal) Y μ α X → extend H X u = u) :
    positiveTest H (fullGroup H.horizontal) :=
  d.line_test p.toGenerated (d.based_line p even w n e b) ht (Nat.succ_pos _)

include vol d in
theorem split_euler_fixed (p : Summit (fullGroup H.horizontal) Y μ x)
    (hi : Adapted.Irreducible (fullGroup H.horizontal))
    (nz : ∃ x y z, H.tensor.T x y z ≠ 0) (even : Even (j+1))
    (w : u ∈ stratum e i j) (n : u ≠ 0) (e : axis H α u = Real.exp t • u) (ht : 0 < t)
    (b : ∀ X, Based (fullGroup H.horizontal) Y μ α X → extend H X u = u) :
    globalAffinity D :=
  global_of_tests vol d.polar hi nz (.inr (d.fixed_test p even w n e ht b))

end Data

end QINilpotent.PaperII.RankOne
