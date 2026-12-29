module

public import QINilpotent.PaperII.Diagram.Simple
public import Mathlib.LinearAlgebra.QuadraticForm.Dual

/-! Distinct simple roots have non-positive scalar product.
All lie in one open half-space, so they are independent. -/
@[expose] public section
namespace QINilpotent.PaperII.Diagram
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}

theorem different_nodes (c : Chamber G D) (a : α ∈ nodes G D) (b : β ∈ nodes G D)
    (n : α ≠ β) (m : X ∈ rootSpace G T (-α)) (l : Y ∈ rootSpace G T (-β)) :
    br (X†) Y = 0 := by
  apply no_difference c a b n
  have t := root_bracket c.closed (c.torus.adj_root c.closed c.polar m) l
  rwa [neg_neg,← sub_eq_add_neg] at t

theorem nonpos (c : Chamber G D) (a : α ∈ nodes G D) (b : β ∈ nodes G D) (n : α ≠ β) :
    α (sharp T β) ≤ 0 := by
  obtain ⟨X,m,nx⟩ := mem_adjointWeights.mp b.1.2
  obtain ⟨Y,l,ny⟩ := mem_adjointWeights.mp a.1.2
  have e := mult_norm c m l
  rw [different_nodes c b a n.symm m l,map_zero,sub_zero,mul_assoc] at e
  exact neg_nonneg.mp (nonneg_of_mul_nonneg_left (e ▸ frob_nonneg _)
    (mul_pos (frob_pos nx) (frob_pos ny)))

theorem orthogonal_nodes (c : Chamber G D) (a : α ∈ nodes G D) (b : β ∈ nodes G D)
    (o : β (sharp T α) = 0) (m : X ∈ rootSpace G T (-α)) (l : Y ∈ rootSpace G T (-β)) :
    br X Y = 0 := by
  have n : α ≠ β := by rintro rfl; exact (sharp_pos (ne_of_positive a.1)).ne' o
  exact brackets_vanish c m l (different_nodes c a b n m l) o

theorem independent (c : Chamber G D) :
    LinearIndependent ℝ (fun j : nodes G D => j.val) := by
  let B : LinearMap.BilinForm ℝ (T →ₗ[ℝ] ℝ) :=
    (LinearMap.id : (T →ₗ[ℝ] ℝ) →ₗ[ℝ] T →ₗ[ℝ] ℝ).compl₂ (sharp T).toLinearMap
  exact B.linearIndependent_of_pairwise_le_zero (fun _ n => sharp_pos n) (LinearMap.applyₗ D)
    _ (fun j => j.property.1.1) (fun i j n =>
      nonpos c i.property j.property (fun e => n (Subtype.ext e)))

end QINilpotent.PaperII.Diagram
