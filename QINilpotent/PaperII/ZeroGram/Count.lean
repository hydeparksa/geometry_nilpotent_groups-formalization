module

public import QINilpotent.PaperII.ZeroGram.Basis

/-! Count a level by an injective finite list of its possible multidegrees. -/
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
    {R₁ : Finset (ι → ℤ)} {N₁ : Finset ι}
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

variable {κ : Type*} {r : κ → Option ι → ℤ}

theorem count_sum (k : ∀ i, r i none = (n:ℤ)+1) (g : Function.Injective r) (s : Finset κ) :
    finrank ℝ (⨆ i ∈ s, s₀.fibre (r i) : Submodule ℝ W) = ∑ i ∈ s, finrank ℝ (s₀.fibre (r i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t b ih =>
    let P := s₀.fibre (r i)
    let Q := ⨆ j ∈ t, s₀.fibre (r j)
    have l : Q ≤ Pᗮ := by
      refine iSup₂_le ?_
      intro j m y h
      rw [Submodule.mem_orthogonal]
      exact fun _ u => s₀.perpendicular (by rw [k]; omega) ((k i).trans (k j).symm)
        (g.ne (fun e => b (e.symm ▸ m))) u h
    have d : P ⊓ Q = ⊥ :=
      bot_unique ((inf_le_inf_left P l).trans (Submodule.inf_orthogonal_eq_bot _).le)
    have w := Submodule.finrank_sup_add_finrank_inf_eq P Q
    rw [d,finrank_bot,add_zero] at w
    rw [Finset.sum_insert b,← ih,Finset.iSup_insert]
    exact w

theorem count [Fintype κ] (k : ∀ i, r i none = (n:ℤ)+1) (g : Function.Injective r)
    (u : ∀ b, b none = (n:ℤ)+1 → s₀.present b → ∃ i, r i = b) :
    finrank ℝ (s₀.level n) = ∑ i, finrank ℝ (s₀.fibre (r i)) := by
  have t : s₀.level n = ⨆ i ∈ (Finset.univ : Finset κ), s₀.fibre (r i) := by
    refine le_antisymm (s₀.level_le ?_) (iSup₂_le fun j _ => s₀.in_level (k j))
    intro b l v
    obtain ⟨i,rfl⟩ := u b l ⟨by omega,v⟩
    exact le_iSup₂ (f := fun i (_ : i ∈ (Finset.univ : Finset κ)) => s₀.fibre (r i))
      i (Finset.mem_univ _)
  rw [t,s₀.count_sum k g]

end Spectrum

end QINilpotent.PaperII.Higher
