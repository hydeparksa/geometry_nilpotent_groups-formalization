module

public import QINilpotent.PaperII.ActualWeights.Characters

/-! Carry the strata and their multigraded pieces to the inner product model. -/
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
    {a b : Option ι → ℤ} {o l : ι} {z w : W} {P : Submodule ℝ W}
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

noncomputable def fibre (a : Option ι → ℤ) := (s₀.space a).comap m.map.toLinearMap

noncomputable def level (_s : Spectrum d m) (n : ℕ) :=
  (stratum e (i.comp d.face.subtype) n).comap m.map.toLinearMap

theorem mem_fibre : z ∈ s₀.fibre a ↔ m.map z ∈ s₀.space a := Iff.rfl

theorem mem_level : z ∈ s₀.level n ↔ m.map z ∈ stratum e (i.comp d.face.subtype) n := Iff.rfl

theorem exact_image (a : Option ι → ℤ) : (s₀.fibre a).map m.map.toLinearMap = s₀.space a := by
  rw [fibre,Submodule.map_comap_eq_of_surjective (f := m.map.toLinearMap) m.map.surjective]

theorem dim (a : Option ι → ℤ) : finrank ℝ (s₀.fibre a) = finrank ℝ (s₀.space a) := by
  rw [← s₀.exact_image,LinearEquiv.finrank_map_eq]

theorem active_iff : s₀.fibre a ≠ ⊥ ↔ s₀.space a ≠ ⊥ := by
  rw [← Submodule.one_le_finrank_iff,← Submodule.one_le_finrank_iff,s₀.dim]

theorem level_le (h : ∀ a : Option ι → ℤ, a none = (n:ℤ)+1 →
    s₀.fibre a ≠ ⊥ → s₀.fibre a ≤ P) : s₀.level n ≤ P := by
  have t : stratum e (i.comp d.face.subtype) n ≤ P.map m.map.toLinearMap := by
    refine (s₀.layers n _).mpr ?_
    intro a v l
    rw [← s₀.exact_image a]
    exact Submodule.map_mono (h _ v (s₀.active_iff.mpr l))
  intro z l
  obtain ⟨y,k,b⟩ := t (s₀.mem_level.mp l)
  exact (m.map.injective b : y = z) ▸ k

theorem in_level (h : a none = (n:ℤ)+1) : s₀.fibre a ≤ s₀.level n :=
  fun _ k => s₀.mem h k

end Spectrum

end QINilpotent.PaperII.Higher
