module

public import QINilpotent.PaperII.Opposite.Steps

/-! The lowering word along a certified path gives a non-zero vector in the required fibre. -/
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
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

noncomputable def along (r : List ι) (z : W) := r.foldr (fun i w => s₀.down i w) z

theorem append (r₁ r₂ : List ι) (z : W) :
    s₀.along (r₁ ++ r₂) z = s₀.along r₁ (s₀.along r₂ z) := by
  simp only [along,List.foldr_append]

theorem endpoint (h : Descent d.matrix r₁ a) (u : z ∈ s₀.fibre (Serre.unit none)) (v : z ≠ 0) :
    s₀.along r₁ z ∈ s₀.fibre a ∧ s₀.along r₁ z ≠ 0 := by
  induction h with
  | start => exact ⟨u,v⟩
  | one o h t ih =>
    have p := h.first.symm ▸ (by decide : (0:ℤ) < 1)
    exact ⟨s₀.shift_down p ih.1 o,s₀.descend p ih.1 ih.2 (o := o) (by omega)⟩
  | two o h t ih =>
    have p := h.first.symm ▸ (by decide : (0:ℤ) < 1)
    exact ⟨s₀.shift_down (by simpa [Serre.unit] using p) (s₀.shift_down p ih.1 o) o,
      s₀.two_steps p ih.1 ih.2 t⟩
  | three o h t ih =>
    have p := h.first.symm ▸ (by decide : (0:ℤ) < 1)
    have w := s₀.shift_down (by simpa [Serre.unit] using p) (s₀.shift_down p ih.1 o) o
    exact ⟨s₀.shift_down (by simpa [Serre.unit] using p) w o,s₀.three_steps p ih.1 ih.2 t⟩

theorem line_of_real (h : s₀.present a) (p : Serre.RealDegree d.matrix a) :
    finrank ℝ (s₀.fibre a) = 1 := by
  obtain ⟨o,w⟩ := d.symmetriser.lengths p
  rw [s₀.dim]
  exact s₀.line (s₀.active_iff.mp h.2) (w.symm ▸ mul_pos two_pos (d.scale_pos o))

end Spectrum

end QINilpotent.PaperII.Higher
