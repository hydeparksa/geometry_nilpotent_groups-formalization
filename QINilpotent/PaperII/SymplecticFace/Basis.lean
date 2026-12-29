module

public import QINilpotent.PaperII.SymplecticFace.Last

/-! The six successive vectors form a string of non-zero eigenvectors with distinct eigenvalues. -/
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
    {ι κ : Type*}
    {ρ ψ τ ζ : T →ₗ[ℝ] ℝ} {a b₀ p q : ℕ}
    {z : V} {P Q R : V →L[ℝ] V}
namespace Six
variable (d : Six M D μ α β γ x P Q R)
include d

omit d [FiniteDimensional ℝ V] in
def vectors (x : V) (P Q R : V →L[ℝ] V) : Fin 6 → V :=
  ![x,P x,Q (P x),R (Q (P x)),Q (R (Q (P x))),P (Q (R (Q (P x))))]

omit d [FiniteDimensional ℝ V] in
def labels (μ α β γ : T →ₗ[ℝ] ℝ) : Fin 6 → T →ₗ[ℝ] ℝ :=
  ![μ,μ-α,μ-α-β,μ-α-β-γ,μ-α-β-γ-β,μ-α-β-γ-β-α]

theorem weight (j : Fin 6) : vectors x P Q R j ∈ hSpace T (labels μ α β γ j) := by
  fin_cases j
  · exact d.frame.top
  · exact d.w₁
  · exact d.w₂
  · exact d.w₃
  · exact d.w₄
  · exact d.w₅

omit d [FiniteDimensional ℝ V] in
theorem not_zero (h : X y = x) (m : x ≠ 0) : y ≠ 0 :=
  fun e => m (h.symm.trans (by rw [e,map_zero]))

theorem nonzero (j : Fin 6) : vectors x P Q R j ≠ 0 := by
  have n₀ := d.frame.nonzero
  have n₁ := not_zero d.turn0.1 n₀
  have n₂ := not_zero d.turn1.1 n₁
  have n₃ := not_zero d.turn2.1 n₂
  have n₄ := not_zero d.turn3.1 n₃
  have n₅ := not_zero d.turn4.1 n₄
  fin_cases j
  · exact n₀
  · exact n₁
  · exact n₂
  · exact n₃
  · exact n₄
  exact n₅

theorem independent : LinearIndependent ℝ (vectors x P Q R) := by
  obtain ⟨Z,h⟩ := prescribe d.mark.toChamber (fun _ => 1)
  apply Module.End.eigenvectors_linearIndependent' Z.val.toLinearMap (fun j : Fin 6 => μ Z - j.val)
  · intro j k v
    exact Fin.ext (by exact_mod_cast sub_right_inj.mp v)
  intro j
  refine ⟨End.mem_eigenspace_iff.mpr ?_,d.nonzero j⟩
  have l : labels μ α β γ j Z = μ Z - j.val := by
    fin_cases j <;> norm_num [labels,h _ d.path.left,h _ d.path.middle,h _ d.path.right] <;> ring
  rw [← l]
  exact mem_hSpace.mp (d.weight j) Z

end Six

end QINilpotent.PaperII.Higher
