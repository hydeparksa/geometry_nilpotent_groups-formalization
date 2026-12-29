module

public import QINilpotent.PaperII.FaceQuotient.Three

/-! For a fixed horizontal identification the induced identification of actual second layers is unique. -/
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

omit [DecidableEq ι] [Fintype ι] in
theorem total (d : Listing (fullGroup H.horizontal) Y μ ι)
    {P : Submodule ℝ d.second} (p : ∀ x y, d.pairing x y ∈ P) : P = ⊤ := by
  have t : d.second ≤ P.map d.second.subtype := by
    change stratum _ _ 1 ≤ _
    rw [stratum]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,y,h,rfl⟩
    rw [stratum] at h
    obtain ⟨z,rfl⟩ := h
    exact ⟨_,p x z,rfl⟩
  apply top_unique
  intro u _
  obtain ⟨v,h,e⟩ := t u.property
  exact (Subtype.ext e : v = u) ▸ h

omit [Fintype ι] in
theorem unique_bracket {A : Serre.Datum (Option ι)} {Z₁ : Type*}
    [AddCommGroup Z₁] [Module ℝ Z₁] {p : x ∈ hSpace T μ} {g : d.face →ₗ[ℝ] d.face →ₗ[ℝ] Z₁}
    (h : Nonempty (Presentation A a b (d.summit p) d.lowerOn d.pairing))
    (k : Nonempty (Presentation A a b (d.summit p) d.lowerOn g)) :
    ∃! q : d.second ≃ₗ[ℝ] Z₁, ∀ u v, q (d.pairing u v) = g u v := by
  obtain ⟨q,t⟩ := h.some.unique k.some
  refine ⟨q,t,?_⟩
  intro l s
  have r : LinearMap.ker (l.toLinearMap - q.toLinearMap) = ⊤ := by
    apply d.total
    intro u v
    exact sub_eq_zero.mpr ((s u v).trans (t u v).symm)
  ext w
  exact sub_eq_zero.mp (show w ∈ LinearMap.ker (l.toLinearMap - q.toLinearMap)
    from r.ge Submodule.mem_top)

end Listing

end QINilpotent.PaperII.Higher
