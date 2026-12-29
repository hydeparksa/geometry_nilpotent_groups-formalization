module

public import QINilpotent.PaperII.FaceQuotient.Unique

/-! The actual bracket of two horizontal vectors has values in the second stratum of the face. -/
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

namespace Listing

noncomputable abbrev second (d : Listing (fullGroup H.horizontal) Y μ ι) :=
  stratum e (i.comp d.face.subtype) 1

noncomputable def lowerOn (d : Listing (fullGroup H.horizontal) Y μ ι) (o : ι) :
    Module.End ℝ d.face :=
  (d.lower o).toLinearMap.restrict (fun _ m => d.lower_face o _ m)

def summit (d : Listing (fullGroup H.horizontal) Y μ ι) (h : x ∈ hSpace T μ) : d.face :=
  ⟨x,start_le _ _ h⟩

noncomputable def pairing (d : Listing (fullGroup H.horizontal) Y μ ι) :
    d.face →ₗ[ℝ] d.face →ₗ[ℝ] d.second :=
  LinearMap.mk₂ ℝ (fun x y => ⟨e.ad (i x.val) (i y.val),
    mem_next_stratum (i := i.comp d.face.subtype) x (mem_first_stratum _ _ y)⟩)
    (by intro x y w; apply Subtype.ext; simp)
    (by intro r x y; apply Subtype.ext; simp)
    (by intro x y w; apply Subtype.ext; simp)
    (by intro r x y; apply Subtype.ext; simp)

omit [DecidableEq ι] [Fintype ι] in
theorem pairing_val (d : Listing (fullGroup H.horizontal) Y μ ι) (x y : d.face) :
    (d.pairing x y).val = e.ad (i x.val) (i y.val) := rfl

end Listing

end QINilpotent.PaperII.Higher
