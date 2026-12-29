module

public import QINilpotent.PaperII.Absolute.Labels

/-! Every non-top real fibre is detected by raising, including the dominant short weight inside an adjoint module. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {C : Chain L n} {N : Submodule ℝ L}
    {ι : Type*} [DecidableEq ι] [Fintype ι] {d : Listing (fullGroup H.horizontal) Y μ ι}
    {a₀ : Option ι → ℤ} {m : Model H W}
    {r₁ r₂ : List ι} {a b : Option ι → ℤ} {o l : ι} {z w : W} {P : Submodule ℝ W}
    {R₁ : Finset (ι → ℤ)} {N₁ : Finset ι}
    {w₁ w₂ : ι → ℤ} {q₁ : ι → ℕ}
open Serre
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

theorem detected_positive (t : 0 < a none) (k : 0 < mark d.matrix (some o) a) :
    s₀.Detected a := by
  intro z h v
  by_contra n
  exact s₀.ascend t h n k (v o)

theorem detected_below (h : s₀.present a) (l : RealDegree d.matrix a)
    (u : s₀.present (a-unit (some o))) (k : mark d.matrix (some o) (a-unit (some o)) < 0) :
    s₀.Detected a := by
  obtain ⟨z,m,v⟩ := (Submodule.ne_bot_iff _).mp u.2
  have t := s₀.descend u.1 m v k
  have w := s₀.shift_down u.1 m o
  rw [sub_add_cancel] at w
  intro y f r
  obtain ⟨c,e⟩ := exists_smul_eq_of_finrank_eq_one (s₀.line_of_real h l)
    (x := (⟨_,w⟩ : s₀.fibre a)) (fun b => t (congrArg Subtype.val b)) ⟨_,f⟩
  have j : c • s₀.down o z = y := congrArg Subtype.val e
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [← j,real_inner_smul_left,j,← ContinuousLinearMap.adjoint_inner_right,r o,inner_zero_right,
    mul_zero]

theorem detected_off (p : Profile d.matrix s₀.present a R₁) (g : s₀.Detected a)
    (l : HighestLabel d.matrix R₁ w₁ q₁)
    (k : b none = (offset a w₁) none) (u : s₀.present b) (t : b ≠ offset a w₁) :
    s₀.Detected b := by
  rw [offset_none] at k
  obtain ⟨v,rfl⟩ := offset_exists k
  by_cases n : v = 0
  · rwa [n,offset_zero]
  have m := (p.upper u).resolve_left n
  obtain ⟨o,j|⟨j,r⟩⟩ := l.ascent v m (fun w => t (by rw [w]))
  · exact s₀.detected_positive u.1 (o := o) (by rw [p.centre.offset_mark]; omega)
  apply s₀.detected_below (o := o) u (p.real u n)
  · rw [← offset_up]
    exact p.lower _ j
  rw [← offset_up,p.centre.offset_mark]
  omega

end Spectrum

end QINilpotent.PaperII.Higher
