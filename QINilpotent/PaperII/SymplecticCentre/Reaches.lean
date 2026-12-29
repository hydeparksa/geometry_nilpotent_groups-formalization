module

public import QINilpotent.PaperII.SymplecticCentre.Sharp

/-! Propagation of the equality ratios along the three-vertex path. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
    {b : ℕ}
    {ι κ : Type*} {j l k₀ : ι}
namespace Listing
variable (d : Listing M D μ ι)

theorem linked (h : d.root j (sharp T (d.root l)) < 0) : d.links l j ≠ 0 := by
  have n := distinct (d.node l).1 h
  have g : l ≠ j := fun e => n (congrArg d.root e)
  intro w
  have t := negative (d.ne l) h
  rw [← d.links_eq g,w,Nat.cast_zero] at t
  exact lt_irrefl _ t

theorem first_link : d.label d.first ≠ 0 := fun h => d.inactive h d.marked

theorem reaches_three (m : d.root d.first = α) (r : Set.range d.root = {α,β,γ})
    (c : Chain3 M D α β γ 2 1) : Reaches d.matrix := by
  obtain ⟨b,h⟩ : β ∈ Set.range d.root := by rw [r]; simp
  obtain ⟨k,g⟩ : γ ∈ Set.range d.root := by rw [r]; simp
  have u := d.linked (j := b) (l := d.first)
    (by rw [h,m]; exact c.single.negative one_pos (ne_of_positive c.left.1))
  have v := d.linked (j := k) (l := b)
    (by rw [g,h]; exact c.double.negative (by decide) (ne_of_positive c.middle.1))
  intro w p
  have a : w (some d.first) = w none := p _ _ d.first_link
  have y : w (some b) = w none := (p (some d.first) (some b) u).symm.trans a
  have z : w (some k) = w none := (p (some b) (some k) v).symm.trans y
  rintro (_|j)
  · rfl
  have t : d.root j ∈ ({α,β,γ} : Set _) := r ▸ mem_range_self j
  rcases t with e|e|e
  · rw [d.inj (e.trans m.symm)]; exact a
  · rw [d.inj (e.trans h.symm)]; exact y
  rw [d.inj ((mem_singleton_iff.mp e).trans g.symm)]; exact z

end Listing

end QINilpotent.PaperII.Higher
