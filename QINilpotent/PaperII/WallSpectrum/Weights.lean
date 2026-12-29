module

public import QINilpotent.PaperII.WallSpectrum.Words

/-! Logarithmic weight nθ − j on wall words of degree n and loss j. -/
@[expose] public section
namespace QINilpotent.PaperII.WallSpectrum
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral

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

namespace Setting

variable (d : Setting H Y μ α θ)
include d

theorem letter {k : ℕ} (hx : x ∈ hSpace T (μ - (k:ℝ) • α)) :
    i x ∈ Cut.eig (step H μ α θ) (θ - (k:ℝ)) := by
  have he : x ∈ hSpace T (lossWeight μ α 1 k) := by simpa [lossWeight] using hx
  simpa only [d.loss_value,Nat.cast_one,one_mul] using d.horizontal he

theorem word (h : WallWord e i μ α n k u) :
    u ∈ Cut.eig (step H μ α θ) (((n+1:ℕ):ℝ) * θ - (k:ℝ)) := by
  obtain ⟨a,ma⟩ := d.realises
  induction h with
  | first hx => simpa only [zero_add,Nat.cast_one,one_mul] using d.letter hx
  | @more l n k x u hx _ ih =>
    have eq : ((n+1+1:ℕ):ℝ) * θ - ((l+k:ℕ):ℝ) =
        (θ - (l:ℝ)) + (((n+1:ℕ):ℝ) * θ - (k:ℝ)) := by push_cast; ring
    rw [eq]
    exact Cut.ad_eig ma (d.letter hx) ih

theorem diagonal : Diagonal e i (step H μ α θ) (wall e i μ α) := by
  refine word_span.le.trans (Submodule.span_le.mpr ?_)
  rintro u ⟨n,k,h⟩
  exact Submodule.subset_span ⟨h.inside,⟨_,h.degree⟩,_,trivial,d.word h⟩

theorem top (hx : x ∈ hSpace T μ) : i x ∈ Cut.eig (step H μ α θ) θ := by
  simpa only [Nat.cast_zero,zero_smul,sub_zero] using
    d.letter (k := 0) (x := x) (by simpa using hx)

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] d in
theorem top_inside (hx : x ∈ hSpace T μ) : i x ∈ wall e i μ α :=
  (WallWord.first (μ := μ) (α := α) (k := 0) (x := x) (by simpa using hx)).inside

end Setting

end QINilpotent.PaperII.WallSpectrum
