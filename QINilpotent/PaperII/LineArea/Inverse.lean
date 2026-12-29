module

public import QINilpotent.PaperII.Crossing.Atlas
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! On the part of a translated line in one sheet, the test
has an ordinary derivative within the set of parameters. At
non-zero speed the scalar function is injective there. -/
@[expose] public section
namespace QINilpotent.PaperII.Crossing.Sheet
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Swept

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] {μ : Measure G}
    {x : G} {v : V} {s U W : Set G} {a b f g : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}
    {K : Set G} {r t u : ℝ} {w : G} {C : ℝ≥0}
    {S : Set G} {d ε : ℝ} {τ : G → ℝ}

variable (q : Sheet H F f v K) (w : G)

noncomputable def times (_ : Sheet H F f v K) (w : G) := path H.horizontal w v ⁻¹' (F '' K)

noncomputable def branch (_ : Sheet H F f v K) (w : G) :=
  Function.invFunOn F K ∘ path H.horizontal w v

theorem on_sheet (h : t ∈ q.times w) : q.branch w t ∈ K :=
  Function.invFunOn_mem h

theorem delivered (h : t ∈ q.times w) : F (q.branch w t) = path H.horizontal w v t :=
  Function.invFunOn_eq h

include q in
theorem inj : InjOn F K :=
  fun _ m _ b e => unique (q.fits _ b) (q.fits _ m).source e

theorem levels :
    {t | (w,t) ∈ tube H.horizontal v F f K} = (f ∘ q.branch w) '' q.times w := by
  ext t
  rw [mem_ofPred_eq,mem_tube]
  constructor
  · rintro ⟨x,m,s,p,rfl⟩
    refine ⟨s,⟨x,m,p⟩,congrArg f ?_⟩
    rw [branch,Function.comp_apply,← p]
    exact q.inj.leftInvOn_invFunOn m
  · rintro ⟨s,k,rfl⟩
    exact ⟨_,q.on_sheet w k,s,q.delivered w k,rfl⟩

theorem derivative (t : ℝ) (h : t ∈ q.times w) :
    HasDerivWithinAt (f ∘ q.branch w) (q.d (path H.horizontal w v t)) (q.times w) t := by
  rw [← q.delivered w h,q.agrees _ (q.on_sheet w h)]
  exact (q.trace _ (q.on_sheet w h)).deriv (fun _ m =>
    (q.fits _ (q.on_sheet w m)).source) (fun _ => q.delivered w) h

theorem injective (n : q.orientation ≠ 0) : InjOn (f ∘ q.branch w) (q.times w) := by
  intro r a t b e
  apply sub_eq_zero.mp
  apply q.separates n _ (q.on_sheet w b) _ (q.on_sheet w a) _ _ e
  rw [q.delivered w a,q.delivered w b,line_add,add_sub_cancel]

end QINilpotent.PaperII.Crossing.Sheet
