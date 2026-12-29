module

public import QINilpotent.PaperII.FaceQuotient.Actual

/-! Presentations of all three rank-two rows. -/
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

open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}
open Table
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

theorem presented (f : Frame (fullGroup H.horizontal) Y μ x) (r₀ : Reduction.Reduced H vol B)
    (g : s₀.FaithfulOff 1 a) (k : s₀.FaithfulOff 2 b) :
    Nonempty (Presentation d.matrix a b (d.summit f.top) d.lowerOn d.pairing) := by
  obtain ⟨p⟩ := s₀.place f r₀
  exact ⟨p.actual f.top g k⟩

end Spectrum

section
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
    {d : Listing (fullGroup H.horizontal) Y μ (Fin 2)}
    {a₀ : Option (Fin 2) → ℤ} {m : Model H W}
    {r₁ r₂ : List (Fin 2)} {a b : Option (Fin 2) → ℤ} {o l : (Fin 2)} {z w : W} {P : Submodule ℝ W}
open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}
open Table
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

theorem presentA (f : Frame (fullGroup H.horizontal) Y μ x) (r₀ : Reduction.Reduced H vol B)
    (q : d.matrix = aTwo) (t : s₀.level 1 ≠ ⊥) :
    Nonempty (Presentation aTwo (midA 1) (midA 2) (d.summit f.top) d.lowerOn d.pairing) := by
  have u := s₀.rowA1 f q
  have v := s₀.rowA2 f q t
  rw [← q]
  refine s₀.presented f r₀ (u.faithful ?_ one_pos) (v.faithful ?_ two_pos)
  · rw [q]
    exact Table.coverA (q ▸ u.table)
  rw [q]
  exact Table.coverA (q ▸ v.table)

theorem presentS (f : Frame (fullGroup H.horizontal) Y μ x) (r₀ : Reduction.Reduced H vol B)
    (q : d.matrix = gShort) (t : s₀.level 1 ≠ ⊥) :
    Nonempty (Presentation gShort (midS 1) (midS 2) (d.summit f.top) d.lowerOn d.pairing) := by
  have u := s₀.rowS1 f q
  have v := s₀.rowS2 f q t
  rw [← q]
  refine s₀.presented f r₀ (u.faithful ?_ one_pos) (v.faithful ?_ two_pos)
  · rw [q]
    exact Table.coverS (q ▸ u.table) (by decide)
  rw [q]
  exact Table.coverS (q ▸ v.table) (by decide)

theorem presentL (f : Frame (fullGroup H.horizontal) Y μ x) (r₀ : Reduction.Reduced H vol B)
    (q : d.matrix = gLong) (t : s₀.level 1 ≠ ⊥) :
    Nonempty (Presentation gLong (midL 1) (midL 2) (d.summit f.top) d.lowerOn d.pairing) := by
  have u := s₀.rowL1 f q
  have v := s₀.rowL2 f q t
  rw [← q]
  refine s₀.presented f r₀ (u.faithful ?_ one_pos) (v.faithful ?_ two_pos)
  · rw [q]
    exact Table.coverL (q ▸ u.table)
  rw [q]
  exact Table.coverL (q ▸ v.table)

end Spectrum
end

end QINilpotent.PaperII.Higher
