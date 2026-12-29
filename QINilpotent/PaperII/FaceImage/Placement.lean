module

public import QINilpotent.PaperII.FaceImage.Lift

/-! All relations of the enlarged presentation. The extra row is the first horizontal relation. -/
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
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] {i : V →ₗ[ℝ] L}
    {P : ι → V →L[ℝ] V} {R : ι → LieDerivation ℝ L L}
namespace Listing
variable (d : Listing M D μ ι)

theorem inactive (h : d.label j = 0) : d.root j ∉ active M D μ := by
  intro m
  have t := (d.label_eq j).trans (d.labels j m).1
  simp [h] at t

theorem placement (f : Frame M D μ x) (g : LieSubalgebra.lieSpan ℝ L (Set.range i) = ⊤)
    (u : ∀ j, UnitLowering M (d.root j) (P j)) (v : ∀ j, Lifts i (P j) (R j))
    (h : ∀ j, ⁅i x,i (P j x)⁆ = 0) :
    Serre.Placement d.matrix (i x) R where
  old j l n := by
    have e := (v j).iter (v l) (d.links j l + 1)
    rw [d.old_string n (u j) (u l)] at e
    exact e.unique g Lifts.zero
  column j := by
    change ((R j).toLinearMap ^ (d.label j + 1)) (i x) = 0
    rw [(v j).power]
    rcases d.binary j with b|b
    · have a := f.kill f.highest (d.node j).1 (d.inactive b) (u j).1 f.top
      simp [b,a]
    have a := f.simple_square (d.node j) (by rw [← d.label_eq,b,Nat.cast_one]) (u j)
    rw [b,show 1+1 = (2 : ℕ) from rfl,pow_two,mul_apply_eq_comp,a,map_zero]
  row j := by
    change Serre.iter (i x) (d.label j) (R j (i x)) = 0
    rw [v j x]
    rcases d.binary j with b|b
    · rw [b,Serre.iter_zero,f.kill f.highest (d.node j).1 (d.inactive b) (u j).1 f.top,map_zero]
    rw [b]
    exact h j

end Listing

end QINilpotent.PaperII.Higher
