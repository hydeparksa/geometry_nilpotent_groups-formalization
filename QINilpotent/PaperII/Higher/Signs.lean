module

public import QINilpotent.PaperII.Higher.Marks

/-! Record the signs of the highest line and the simple root lines by an integral Cartan direction. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
    {b : ℕ}

structure Signs (M : Subgroup (V ≃ₗ[ℝ] V)) (μ : T →ₗ[ℝ] ℝ)
    (J : Set (T →ₗ[ℝ] ℝ)) (A : V →L[ℝ] V) (b : ℕ) (H : T) : Prop where
  compact : A ∈ operators (K M)
  top : ∀ x ∈ hSpace T μ, A x = (-1:ℝ)^b • x
  lower : ∀ α ∈ J, ∃ l : ℕ, -α H = (l:ℝ) ∧
    ∀ X ∈ rootSpace M T (-α), rot A X = (-1:ℝ)^l • X

namespace Frame
variable (f : Frame M D μ x)
include f

theorem root_sign (a : α ∈ nodes M D) (m : A ∈ operators (Mstar M D))
    (t : (mem_Mstar.mp m).1.twist α = α) :
    (∀ X ∈ rootSpace M T (-α), rot A X = X) ∨
    (∀ X ∈ rootSpace M T (-α), rot A X = -X) := by
  obtain ⟨X,p,n⟩ := mem_adjointWeights.mp a.1.2
  have g := (mem_Mstar.mp m).1
  have h := g.root f.closed p
  rw [show g.twist (-α) = -α from congrArg Neg.neg t] at h
  obtain ⟨r,z⟩ := Edge.line_smul p n (f.lines a) h
  have eq := rot_isometry g.orthogonal X X
  rw [← z,map_smul (frob),LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← sq] at eq
  have u := mul_right_cancel₀ (frob_pos n).ne' (eq.trans (one_mul _).symm)
  rcases sq_eq_one_iff.mp u with rfl | rfl
  · left
    intro Y l
    obtain ⟨s,rfl⟩ := Edge.line_smul p n (f.lines a) l
    rw [map_smul,← z,one_smul]
  right
  intro Y l
  obtain ⟨s,rfl⟩ := Edge.line_smul p n (f.lines a) l
  rw [map_smul,← z,neg_one_smul,smul_neg]

theorem signs (j : J ⊆ nodes M D) (m : A ∈ operators (Mstar M D))
    (t : ∀ α ∈ J, (mem_Mstar.mp m).1.twist α = α) : ∃ b H, Signs M μ J A b H := by
  classical
  let P (α : T →ₗ[ℝ] ℝ) := ∀ X ∈ rootSpace M T (-α), rot A X = X
  obtain ⟨H,z⟩ := prescribe f.toChamber (fun α => if P α then 0 else -1)
  have w : ∃ b : ℕ, A x = (-1:ℝ)^b • x := by
    rcases f.sign m with v|v
    · exact ⟨0,by rw [pow_zero,one_smul,v]⟩
    exact ⟨1,by rw [pow_one,neg_one_smul,v]⟩
  obtain ⟨b,v⟩ := w
  refine ⟨b,H,(mem_Mstar.mp m).1.orthogonal,?_,?_⟩
  · intro y l
    obtain ⟨r,rfl⟩ := f.scalar l
    rw [map_smul,v,smul_comm]
  intro α a
  by_cases q : P α
  · exact ⟨0,by simp [z α (j a),q],fun X g => by rw [pow_zero,one_smul,q _ g]⟩
  exact ⟨1,by simp [z α (j a),q],fun X g => by rw [pow_one,neg_one_smul,
    (f.root_sign (j a) m (t _ a)).resolve_left q X g]⟩

end Frame

end QINilpotent.PaperII.Higher
