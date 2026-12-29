module

public import QINilpotent.PaperII.SimpleSign.Support

/-! A three-vertex path with a double edge has no symmetry preserving both lengths and incidences. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering WallSpectrum
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
    {b : ℕ}
    {ι κ : Type*}
    {ρ ψ τ ζ : T →ₗ[ℝ] ℝ} {a b₀ p q : ℕ}
namespace Chain3
variable (d : Chain3 M D α β γ p q)
include d

theorem subset : ({α,β,γ} : Set _) ⊆ nodes M D :=
  insert_subset d.left (insert_subset d.middle (singleton_subset_iff.mpr d.right))

theorem first_ne : α ≠ β :=
  distinct d.left.1 (d.single.negative one_pos (ne_of_positive d.left.1))

theorem last_ne (u : 0 < p) : β ≠ γ :=
  distinct d.middle.1 (d.double.negative u (ne_of_positive d.middle.1))

theorem ends_ne : α ≠ γ := by
  intro n
  exact (sharp_pos (ne_of_positive d.left.1)).ne' (by simpa only [← n] using d.apart)

theorem same : factor α = factor β :=
  d.single.equal (ne_of_positive d.left.1) (ne_of_positive d.middle.1)

theorem different (n : p ≠ q) : factor β ≠ factor γ := by
  have v := ne_of_positive d.middle.1
  have e := d.double.ratio v (ne_of_positive d.right.1)
  intro w
  rw [← w] at e
  exact n (by exact_mod_cast mul_right_cancel₀ (factor_pos v).ne' e)

theorem separates (c : Chamber M D) (u : 0 < p) (n : p ≠ q)
    (l : Wall.Full {α,β,γ} ξ) : SeparatesNodes M D {α,β,γ} ξ := by
  intro X b k
  let t := (mem_Mstar.mp b).1
  have s (ρ) (r : ρ ∈ ({α,β,γ} : Set _)) := twist_support c d.subset l b k r
  have f : factor α ≠ factor γ := fun e => d.different n (d.same.symm.trans e)
  have g : t.twist γ = γ := by
    rcases s γ (by simp) with h|h|h
    · exact (f (Frame.same_length b h).symm).elim
    · exact (d.different n (Frame.same_length b h).symm).elim
    exact h
  have a : t.twist α = α := by
    rcases s α (by simp) with h|h|h
    · exact h
    · have w := twist_pair t γ α
      rw [g,show t.twist α = β from h,sharp_symm γ α,d.apart] at w
      exact ((d.double.negative u (ne_of_positive d.middle.1)).ne w).elim
    exact (f (Frame.same_length b h)).elim
  have v : t.twist β = β := by
    rcases s β (by simp) with h|h|h
    · exact (d.first_ne (twist_inj t (a.trans (show t.twist β = α from h).symm))).elim
    · exact h
    exact (d.different n (Frame.same_length b h)).elim
  rintro ρ (rfl|rfl|rfl)
  · exact a
  · exact v
  exact g

end Chain3

end QINilpotent.PaperII.Higher
