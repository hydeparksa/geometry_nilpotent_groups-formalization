module

public import QINilpotent.PaperII.WallVolume.Connected

/-! Fixing the long line forces the positive determinant to be one. A reversing symmetry has order two on characters. -/
@[expose] public section
namespace QINilpotent.PaperII.WallVolume
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open WallSpectrum DoubleWall
open Edge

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
    {U R₀ : V →L[ℝ] V}

theorem Member.long_sign (m : Member M Y α X) (d : Pair M Y α) (r : multiplicity M (α+α) = 1) :
    (∀ Z ∈ rootSpace M T (-(α+α)), rot X Z = Z) ∨
    (∀ Z ∈ rootSpace M T (-(α+α)), rot X Z = -Z) := by
  have l : m.normal.twist (α+α) = α+α := congrArg₂ (· + ·) m.root m.root
  rcases DoubleWall.long_sign r (d.root_symmetry m.normal m.root l).long with t|t
  · left
    intro Z hZ
    exact congrArg Subtype.val (DFunLike.congr_fun t (⟨Z,hZ⟩ : rootSpace M T (-(α+α))))
  · right
    intro Z hZ
    exact congrArg Subtype.val (DFunLike.congr_fun t (⟨Z,hZ⟩ : rootSpace M T (-(α+α))))

variable (d : ActivePair (fullGroup H.horizontal) Y μ α) (s : Setting H Y μ α θ)
include d

theorem Based.trivial (m : Based (fullGroup H.horizontal) Y μ α X)
    (u : multiplicity (fullGroup H.horizontal) (α+α) = 1 →
      ∀ Z ∈ rootSpace (fullGroup H.horizontal) T (-(α+α)), rot X Z = Z) :
    m.orient s = 1 := by
  obtain ⟨B,hB,f⟩ := d.toPair.stabiliser m.normal m.root u
  have b := connected_based d hB
  have p : Proportional (fullGroup H.horizontal) Y μ α B X 1 :=
    ⟨b,m,fun A h => (f A h).trans (one_smul ℝ _).symm⟩
  have t : b.onPositive s = m.onPositive s :=
    LinearMap.ext fun v => Subtype.ext (p.agree d s.node v.property.1)
  exact (congrArg LinearMap.det t.symm).trans (orient_connected s b.toMember hB)

theorem Based.reverse (m : Based (fullGroup H.horizontal) Y μ α X) (h : m.orient s ≠ 1) :
    multiplicity (fullGroup H.horizontal) (α+α) = 1 ∧
      ∀ Z ∈ rootSpace (fullGroup H.horizontal) T (-(α+α)), rot X Z = -Z := by
  have r : multiplicity (fullGroup H.horizontal) (α+α) = 1 := by
    by_contra n
    exact h (m.trivial d s fun e => (n e).elim)
  exact ⟨r,(m.long_sign d.toPair r).resolve_left (fun f => h (m.trivial d s fun _ => f))⟩

theorem Based.orient_sq (m : Based (fullGroup H.horizontal) Y μ α X) :
    m.orient s * m.orient s = 1 := by
  rw [← Member.orient_mul]
  apply (m.mul m).trivial d s
  intro r Z hZ
  rw [rot_mul]
  rcases m.long_sign d.toPair r with t|t
  · rw [t Z hZ,t Z hZ]
  · rw [t Z hZ,map_neg,t Z hZ,neg_neg]

end QINilpotent.PaperII.WallVolume
