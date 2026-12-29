module

public import QINilpotent.PaperII.Relation.Horizontal

/-! Express the coefficient of the two test derivatives using
only the horizontal block. This holds pointwise even before the
almost everywhere identification of that block. -/
@[expose] public section
namespace QINilpotent.PaperII.Relation
open Module Filter Topology Set Metric Weak Forms MeasureTheory NNReal
open MeasureTheory.Measure (IsHaarMeasure)
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    {ξ η ζ : V →L[ℝ] ℝ} {C : Form V 2 →L[ℝ] ℂ}
    {A : V →ₗ[ℝ] V} {J K : V →L[ℝ] V} {a : G → ℂ}
    {P : L →L[ℝ] L} {b χ : G → ℝ} {x y : G}

noncomputable def block (H : Stratified e D i c) (P : L →L[ℝ] L) :=
  H.first.toContinuousLinearMap.comp (P.comp i.toContinuousLinearMap)

noncomputable def value (H : Stratified e D i c) (C : Form V 2 →L[ℝ] ℂ)
    (χ b : G → ℝ) (ζ : V →L[ℝ] ℝ) (x y : G) (P : L →L[ℝ] L) :=
  let A := block H P
  b y • C (area (diff i e χ x) (ζ.comp A)) +
    χ x • C (area ((diff i e b y).comp A) (ζ.comp A))

theorem value_proj (H : Stratified e D i c) (C : Form V 2 →L[ℝ] ℂ) (χ b : G → ℝ)
    (ζ : V →L[ℝ] ℝ) (x y : G) (P : L →L[ℝ] L) (p : ℂ →L[ℝ] ℝ) :
    p (value H C χ b ζ x y P) =
      piece H (p.comp (lift i C)) (cov (hor H ζ)) χ b 0 (x,y,P) := by
  let R := (H.layer 0).toContinuousLinearMap
  have src : ((gradient e χ x).comp R).comp i.toContinuousLinearMap = diff i e χ x := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (gradient e χ x) (H.layer_eq (mem_first_stratum _ _ v))
  have tgt : (((gradient e b y).comp R).comp P).comp i.toContinuousLinearMap =
      (diff i e b y).comp (block H P) := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (gradient e b y) (H.incl_first (P (i v))).symm
  dsimp only [value,piece,coefficient,boundary]
  rw [map_add,map_smul,map_smul]
  congr 1
  · have eq := area_pull ((gradient e χ x).comp R) ((hor H ζ).comp P) i.toContinuousLinearMap
    rw [src] at eq
    exact congrArg (fun α => b y * p (C α)) eq.symm
  · rw [wedge_pull]
    have eq := area_pull (((gradient e b y).comp R).comp P) ((hor H ζ).comp P)
      i.toContinuousLinearMap
    rw [tgt] at eq
    exact congrArg (fun α => χ x * p (C α)) eq.symm

end QINilpotent.PaperII.Relation
