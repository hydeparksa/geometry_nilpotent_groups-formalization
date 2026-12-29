module

public import QINilpotent.PaperII.SymplecticFace.Span

/-! If equality propagates from the new vertex, only one multidegree can occur in the second layer. -/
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
    {a : V ≃ₗ[ℝ] V} {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {b : ℕ} {C : Chain L n} {N : Submodule ℝ L}
    {ι : Type*} [DecidableEq ι] [Fintype ι] {d : Listing (fullGroup H.horizontal) Y μ ι}
    {a₀ : Option ι → ℤ} {m : Model H W}

def Reaches (A : Serre.Datum (Option ι)) :=
  ∀ v : Option ι → ℝ, (∀ j k, A.bond j k ≠ 0 → v j = v k) → ∀ j, v j = v none

namespace Spectrum
variable (s₀ : Spectrum d m) (t₀ : Trial μ (d.root d.first) (Set.range d.root) ξ)
    (w₀ : ∀ j, d.scale j ≤ 2 * d.scale none) (c₀ : Reaches d.matrix)
include s₀ t₀ w₀ c₀

theorem determined (a : a₀ none = 2) (l : s₀.space a₀ ≠ ⊥) (j : Option ι) :
    (a₀ j : ℝ) = 2 * d.profile ξ j := by
  have y := c₀ (fun k => (a₀ k : ℝ) / d.profile ξ k) (s₀.sharp_two t₀ w₀ a l).2 j
  rw [a,Listing.profile,div_one,Int.cast_ofNat] at y
  exact (div_eq_iff (d.comparison t₀ |>.positive j).ne').mp y

theorem small : finrank ℝ (stratum e (i.comp d.face.subtype) 1) ≤ 1 := by
  by_cases z : stratum e (i.comp d.face.subtype) 1 = ⊥
  · rw [z,finrank_bot]; exact Nat.zero_le _
  obtain ⟨a,p,l⟩ : ∃ a : Option ι → ℤ, a none = 2 ∧ s₀.space a ≠ ⊥ := by
    by_contra! h
    apply z
    refine bot_unique ((s₀.layers 1 _).mpr ?_)
    intro a v
    exact fun b => (b (h a (by simpa using v))).elim
  apply le_trans _ (s₀.sharp_two t₀ w₀ p l).1.le
  apply Submodule.finrank_mono
  apply (s₀.layers 1 _).mpr
  intro b g k
  have r : b none = 2 := by simpa using g
  have eq : b = a := by
    funext j
    exact_mod_cast (s₀.determined t₀ w₀ c₀ r k j).trans (s₀.determined t₀ w₀ c₀ p l j).symm
  rw [eq]

end Spectrum

end QINilpotent.PaperII.Higher
