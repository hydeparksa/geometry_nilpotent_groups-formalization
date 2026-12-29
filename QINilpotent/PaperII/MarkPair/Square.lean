module

public import QINilpotent.PaperII.MarkPair.Raise

/-! Two commuting square-zero lowerings generate their four horizontal vectors. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
    {b : ℕ}

namespace Frame
variable (f : Frame M D μ x)
include f

omit f [FiniteDimensional ℝ V] in
theorem stable_span {P : Set V} (t : ∀ v ∈ P, X v ∈ Submodule.span ℝ P) :
    X ∈ preserving (Submodule.span ℝ P) :=
  show Submodule.span ℝ P ≤ (Submodule.span ℝ P).comap X.toLinearMap from
    Submodule.span_le.mpr fun _ h => t _ h

theorem square_le (a : α ∈ nodes M D) (v : β ∈ nodes M D)
    (p : UnitLowering M α X) (r : UnitLowering M β Y) (w : Commute X Y)
    (t : X (X x) = 0) (u : Y (Y x) = 0)
    (h : x ∈ E) (g : X x ∈ E) (k : Y x ∈ E) (l : X (Y x) ∈ E) :
    piece μ {α,β} ≤ E := by
  let P : Set V := {x,X x,Y x,X (Y x)}
  let Q := Submodule.span ℝ P
  have bx : X x ∈ Q := Submodule.subset_span (by simp [P])
  have by₁ : Y x ∈ Q := Submodule.subset_span (by simp [P])
  have bxy : X (Y x) ∈ Q := Submodule.subset_span (by simp [P])
  have d (v : V) : X (Y v) = Y (X v) := DFunLike.congr_fun w v
  have s : Q ≤ E := by
    refine Submodule.span_le.mpr ?_
    simp only [P,Set.insert_subset_iff,Set.singleton_subset_iff]
    exact ⟨h,g,k,l⟩
  refine le_trans (f.minimal_by_lines (E := Q) ?_ (Submodule.subset_span (by simp [P])) ?_) s
  · exact Set.insert_subset a (Set.singleton_subset_iff.mpr v)
  intro δ m
  rcases m with rfl|rfl
  · refine ⟨X,p,stable_span ?_⟩
    rintro y (rfl|rfl|rfl|rfl)
    · exact bx
    · rw [t]; exact Q.zero_mem
    · exact bxy
    rw [d x,d (X x),t,map_zero]; exact Q.zero_mem
  refine ⟨Y,r,stable_span ?_⟩
  rintro y (rfl|rfl|rfl|rfl)
  · exact by₁
  · rw [← d]; exact bxy
  · rw [u]; exact Q.zero_mem
  rw [← d,u,map_zero]; exact Q.zero_mem

end Frame

end QINilpotent.PaperII.Higher
