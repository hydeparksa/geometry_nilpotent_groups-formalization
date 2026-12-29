module

public import QINilpotent.PaperII.Rotations.Ordered
public import QINilpotent.PaperII.Rotations.Conclusion

/-! The image is exactly the skew normaliser of the generator
subspace. In the exceptional dimensions the action on the long
space identifies it, including its bracket, with so(7). -/
@[expose] public section
namespace QINilpotent.PaperII.DoubleWall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Edge
open Rotations

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
variable (d : Pair G D α)

theorem Pair.mem_image {A : Module.End ℝ (rootSpace G T (-α))} :
    A ∈ d.system.image ↔ A ∈ d.system.short.skew ∧
      ∀ z, A * d.system.J z - d.system.J z * A ∈ LinearMap.range d.system.J := by
  rw [d.full_image,d.system.normaliser_iff d.pos]

theorem Pair.ordered (r : multiplicity G (α+α) = 7) :
    d.system.image = d.system.ordered := by
  rw [d.full_image]
  exact d.system.ordered_eq (fun {_ _} n =>
    frame_orthogonal (parameterCore G (ne_of_positive d.long)) n) (d.trivial_kernel r)

noncomputable def Pair.soSeven (r : multiplicity G (α+α) = 7) :
    d.system.long.skew ≃ₗ[ℝ] d.system.normaliser :=
  d.system.equivalence d.pos (d.trivial_kernel r)

theorem Pair.soSeven_bracket (r : multiplicity G (α+α) = 7) (L M : d.system.long.skew) :
    (d.soSeven r ⟨L.val * M.val - M.val * L.val,
      d.system.long.commutator L.property M.property⟩).val =
        (d.soSeven r L).val * (d.soSeven r M).val - (d.soSeven r M).val * (d.soSeven r L).val :=
  d.system.lift_bracket (d.trivial_kernel r) L.property M.property

end QINilpotent.PaperII.DoubleWall
