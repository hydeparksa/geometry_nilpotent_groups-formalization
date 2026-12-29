module

public import QINilpotent.PaperII.FaceQuotient.Place

/-! Orthogonality separates the kernel of the actual map into its multidegrees. -/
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
open Serre
namespace Spectrum
variable {s₀ : Spectrum d m} {v₁ v₂ : Positive ℝ d.matrix}
    {k₁ : ℤ}

namespace FaceMap
variable (p : s₀.FaceMap x)
include p

theorem separate (k : 0 < k₁) (m₁ : v₁ ∈ layer ℝ d.matrix none k₁)
    (u : p.map v₁ = 0) (N : Submodule ℝ (Positive ℝ d.matrix))
    (h : ∀ a, a none = k₁ → ∀ v ∈ slice ℝ d.matrix a, p.map v = 0 → v ∈ N) :
    v₁ ∈ N := by
  let S := fun a : {a : Option ι → ℤ // a none = k₁} => slice ℝ d.matrix a.val
  obtain ⟨v,t,e⟩ := (Submodule.mem_iSup_iff_exists_finsupp S v₁).mp m₁
  change ∑ a ∈ v.support, v a = v₁ at e
  rw [← e,map_sum] at u
  rw [← e]
  refine N.sum_mem fun a l => h _ a.property _ (t a) ?_
  have eq := congrArg (fun w => ⟪w,p.map (v a)⟫) u
  rw [sum_inner,inner_zero_left,Finset.sum_eq_single_of_mem a l] at eq
  · exact inner_self_eq_zero.mp eq
  intro b _ q
  exact s₀.perpendicular (k.trans_eq b.property.symm) (b.property.trans a.property.symm)
    (Subtype.val_injective.ne q) (p.graded (k.trans_eq b.property.symm) (t b))
      (p.graded (k.trans_eq a.property.symm) (t a))

theorem survives (h : s₀.present a) :
    (slice ℝ d.matrix a).map p.map ≠ ⊥ := by
  intro g
  obtain ⟨z,l,r⟩ := (Submodule.ne_bot_iff _).mp h.2
  obtain ⟨n,k⟩ : ∃ n : ℕ, a none = (n:ℤ)+1 := ⟨(a none-1).toNat,by have := h.1; omega⟩
  have t : layer ℝ d.matrix none ((n:ℤ)+1) ≤ (ℝ ∙ z)ᗮ.comap p.map := by
    refine block_le ?_
    intro b j v u
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    by_cases q : a = b
    · subst b
      have m : p.map v = 0 := g.le ⟨v,u,rfl⟩
      rw [m,inner_zero_left]
    exact s₀.perpendicular (by omega) (j.trans k.symm) (Ne.symm q) (p.graded (by omega) u) l
  have w := Submodule.map_le_iff_le_comap.mpr t
  rw [p.onto] at w
  exact r (inner_self_eq_zero.mp
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (w (s₀.in_level k l))))

end FaceMap
end Spectrum

end QINilpotent.PaperII.Higher
