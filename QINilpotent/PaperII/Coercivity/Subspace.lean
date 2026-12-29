module

public import QINilpotent.PaperII.Coercivity.Control

/-! Comparison on a subspace only requires the argument to lie in
the subspace on the prescribed subgroup. -/
@[expose] public section
namespace QINilpotent.PaperII.Coercivity
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Homology Detection Cartan
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {M : Subgroup (V ≃ₗ[ℝ] V)} {m : ℝ} {f g : (V ≃ₗ[ℝ] V) → ℝ}

theorem controlled_subspace {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] {ι : Type*}
    (S : Submodule ℝ E) (p : (V ≃ₗ[ℝ] V) → E) (u : ι → E →ₗ[ℝ] F)
    (b : ∀ a ∈ M, p a ∈ S) (k : ∀ x ∈ S, (∀ j, u j x = 0) → x = 0)
    (h : ∀ j, Controlled H M m (fun a => ‖u j (p a)‖^2)) :
    Controlled H M m (fun a => ‖p a‖^2) := by
  classical
  let y (a : V ≃ₗ[ℝ] V) : S := if ma : a ∈ M then ⟨p a,b _ ma⟩ else 0
  have eq (a) (ma : a ∈ M) : (y a).val = p a := by simp only [y,dite_eq_left ma]
  have z (x : S) (hz : ∀ j, (u j).domRestrict S x = 0) : S.subtype x = 0 := k _ x.property hz
  have c (j : ι) : Controlled H M m (fun a => ‖(u j).domRestrict S (y a)‖^2) := by
    apply (h j).mono
    intro a ma _
    change ‖u j (y a).val‖^2 ≤ ‖u j (p a)‖^2
    rw [eq _ ma]
  have d := controlled_family y (fun j => (u j).domRestrict S) S.subtype z c
  exact d.mono fun a ma _ => le_of_eq (congrArg (fun Z => ‖Z‖^2) (eq a ma).symm)

end QINilpotent.PaperII.Coercivity
