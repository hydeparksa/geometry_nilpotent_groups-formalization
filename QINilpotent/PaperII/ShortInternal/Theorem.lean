module

public import QINilpotent.PaperII.ShortInternal.Rank
public import QINilpotent.PaperII.Path.Commute

/-! Verification of short:rank in both cases of short:face. In the noncommuting case the internal action makes the horizontal centre vanish. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Variation MatrixGroup Orbit Retract Adapted Roots
open QINilpotent.PaperII.Span Strings Diagram Parabolic
open Stratified Admissible Flow
open scoped InnerProduct
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S J : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
variable {R : Type*} [AddCommGroup R] [Module ℝ R] {d : Loss.System (fullGroup H.horizontal) T R}

theorem centre_zero (s : InternalSimple d) (n : ¬Path.Commutes e i (d.row 0))
    (m : x ∈ d.row 0) (k : ∀ v ∈ d.row 0, e.ad (i v) (i x) = 0) : x = 0 := by
  by_contra v
  let R := d.row 0
  let E := R ⊓ Path.centraliser e i R
  have t : E ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨x,⟨m,
    (Submodule.mem_iInf _).mpr (fun y => k _ y.property)⟩,v⟩
  have p : R ≤ E := by
    refine s E inf_le_left t (fun X a u z => ?_)
    exact ⟨a.row 0 _ z.1,Path.central_stable a.alg (a.row 0) _ z.2⟩
  exact n fun y hy w hw => (Submodule.mem_iInf _).mp (p hw).2 ⟨y,hy⟩

theorem face_rank (p : Generated (fullGroup H.horizontal) Y μ)
    (j : J ⊆ nodes (fullGroup H.horizontal) Y) (o : Outside (fullGroup H.horizontal) Y J Z)
    (l : finrank ℝ (hSpace T μ) = 1)
    (h : ¬Path.Commutes e i (piece μ J) ∨ FaceOrbit.Wide (fullGroup H.horizontal) Y μ J) :
    FaceRank H (piece μ J) := by
  intro a m thin
  by_contra f
  obtain ⟨r,q⟩ := drop p j m f
  let E := piece μ J
  let A := compression E a
  obtain ⟨v,t⟩ := thin
  have d : A.ker ≤ ℝ ∙ v := fun y z => (t _ z).1
  have b : finrank ℝ A.ker ≤ 1 := by
    apply (Submodule.finrank_mono d).trans
    by_cases z : v = 0
    · rw [Submodule.span_singleton_eq_bot.mpr z,finrank_bot]
      decide
    rw [finrank_span_singleton z]
  rcases h with n|w
  · have c : ∀ x ∈ E, (∀ y ∈ E, e.ad (i y) (i x) = 0) → x = 0 := by
      intro z
      have u := centre_zero (H := H) (x := z) (face_simple p j o l)
      rw [Loss.quotient_row p o] at u
      exact u n
    obtain ⟨x,k,z⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show A.ker ≠ ⊥ from fun a => by
        change 0 < finrank ℝ A.ker at r
        rw [a,finrank_bot] at r
        exact lt_irrefl _ r)
    refine z (Subtype.ext (c x.val x.property ?_))
    intro y a
    have d := (t x k).2 ⟨y,a⟩
    rw [ExpChart.ad_skew H.smooth]
    have w : e.ad (i x.val) (i y) = 0 :=
      ((included H E).lie _ _).symm.trans (congrArg Subtype.val d)
    rw [w,neg_zero]
  · exact (show ¬ 2 ≤ 1 by decide) ((q w).trans b)

end QINilpotent.PaperII.Short
