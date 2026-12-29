module

public import QINilpotent.PaperII.WallVolume.Long

/-! Every non-trivial normalised determinant character is the character of the long line. -/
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
    {C : Chain L n}

def Trivial (s : Setting H Y μ α θ) : Prop :=
  ∀ X, ∀ m : Based (fullGroup H.horizontal) Y μ α X, m.orient s = 1

def LongCharacter (s : Setting H Y μ α θ) : Prop :=
  multiplicity (fullGroup H.horizontal) (α+α) = 1 ∧
  ∀ X, ∀ m : Based (fullGroup H.horizontal) Y μ α X,
    ∀ Z ∈ rootSpace (fullGroup H.horizontal) T (-(α+α)), rot X Z = m.orient s • Z

theorem dichotomy (d : ActivePair (fullGroup H.horizontal) Y μ α)
    (s : Setting H Y μ α θ) : Trivial s ∨ LongCharacter s := by
  by_cases f : Trivial s
  · exact .inl f
  unfold Trivial at f
  push Not at f
  obtain ⟨U,b,u⟩ := f
  have r := (b.reverse d s u).1
  refine .inr ⟨r,fun X m Z hZ => ?_⟩
  rcases m.long_sign d.toPair r with g|g
  · rw [g Z hZ,m.trivial d s (fun _ => g),one_smul]
  have prod : m.orient s * b.orient s = 1 := by
    rw [← Member.orient_mul]
    apply (m.mul b).trivial d s
    intro _ A hA
    rw [rot_mul,(b.reverse d s u).2 A hA,map_neg,g A hA,neg_neg]
  have neg : b.orient s = -1 := by
    have e : (b.orient s - 1) * (b.orient s + 1) = 0 := by
      nlinarith [b.orient_sq d s]
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr u))
  rw [neg] at prod
  rw [g Z hZ,show m.orient s = -1 by linarith,neg_one_smul]

theorem Volume.suffices_class (b : Volume H μ α θ) (d : ActivePair (fullGroup H.horizontal) Y μ α)
    (s : Setting H Y μ α θ) (cut : 1 < θ) (hc : C ∈ cyclesOn H (zeroPart H μ α θ) n)
    (nz : C ∉ boundsOn H (zeroPart H μ α θ) n)
    (cw : chainWeight e D j C) (lk : (j:ℝ) * θ = (k:ℝ)) (parity : Even (b.degree+j))
    (fix : ∀ X, ∀ m : Based (fullGroup H.horizontal) Y μ α X,
      pushChain (extend H X) _ C = m.orient s • C) :
    positiveTest H (fullGroup H.horizontal) := by
  refine b.test s cut hc nz cw lk (fun X => based_fixed d (b.weight cw) parity ?_)
  intro U m
  rw [m.character s b,fix U m,map_smul,smul_smul,m.orient_sq d s,one_smul]

end QINilpotent.PaperII.WallVolume
