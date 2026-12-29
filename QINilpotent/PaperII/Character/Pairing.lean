module

public import QINilpotent.PaperII.Character.Swap

/-! Separate the two chains by homogeneous cocycles. For equal
exponents the swap coefficient may be taken to be a sign. For distinct
exponents use one more diagonal pullback to make it zero. -/
@[expose] public section
namespace QINilpotent.PaperII.Character
open Module Set Parity Bigrading
open scoped ContDiff

open Forms Variation Adapted Homology Retract
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {x y : V} {s t : ℝ} {ι : Type} [Fintype ι] {b : Basis ι ℝ L}
    {w : ι → Parity.Degree} {P : Multiset Parity.Degree}
    {p : Parity.Degree} {z : Chain L (n+1)} {α : Form L (n+1)}
    {τ u : V ≃ₗ[ℝ] V} {J U : L →L[ℝ] L}

omit [FiniteDimensional ℝ V]

theorem Representative.form (h : Representative H x y p j z) :
    ∃ α ∈ cocycles H (n+1) j, z α = 1 := by
  obtain ⟨α,m,k⟩ : ∃ α ∈ cocycles H (n+1) j, z α ≠ 0 := by
    by_contra! no
    exact h.nonzero ⟨h.cycle,LinearMap.mem_ker.mpr
      (LinearMap.ext fun α => no α.val α.property)⟩
  exact ⟨_,Submodule.smul_mem _ (z α)⁻¹ m,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ k]⟩

theorem pull (m : Realises H a A) (u : α ∈ cocycles H (n+1) j) :
    α.compContinuousLinearMap A ∈ cocycles H (n+1) j :=
  ⟨closed_pull m u.1,weight_pull m u.2⟩

theorem Representative.sign (h : Representative H x y p j z) (r : Swap H x y τ J) :
    ∃ (η : ℝ), (η = 1 ∨ η = -1) ∧ ∃ α ∈ cocycles H (n+1) j,
      z α = 1 ∧ pushChain J _ z α = η := by
  obtain ⟨α,u,d⟩ := h.form
  by_cases eq : pushChain J _ z α = -1
  · exact ⟨-1,Or.inr rfl,α,u,d,eq⟩
  let β := α + α.compContinuousLinearMap J
  have b : β ∈ cocycles H (n+1) j := Submodule.add_mem _ u (pull r.realises u)
  have f : z β = 1 + pushChain J _ z α := by rw [show β = α + α.compContinuousLinearMap J from rfl,map_add,d]; rfl
  have nz : z β ≠ 0 := by rw [f]; exact fun a => eq (eq_neg_of_add_eq_zero_right a)
  have g : pushChain J _ z β = z β := by
    rw [f,show β = α + α.compContinuousLinearMap J from rfl,map_add,← Homology.push_apply,r.inv,d,add_comm]
  refine ⟨1,Or.inl rfl,_,Submodule.smul_mem _ (z β)⁻¹ b,?_,?_⟩
  · rw [map_smul,smul_eq_mul,inv_mul_cancel₀ nz]
  rw [map_smul,g,smul_eq_mul,inv_mul_cancel₀ nz]

theorem Representative.distinct (h : Representative H x y p j z)
    (u : Plane H x y) (r : Swap H x y τ J) (ne : p ≠ p.swap) :
    ∃ α ∈ cocycles H (n+1) j, z α = 1 ∧ pushChain J _ z α = 0 := by
  obtain ⟨α,m,d⟩ := h.form
  obtain ⟨a,ma,k,l⟩ := u.scales 2 3 (by norm_num) (by norm_num)
  obtain ⟨A,t⟩ := realisation ma
  have k₁ : pushChain A _ z = code p • z := h.eigen t (by norm_num) (by norm_num) k l
  have k₂ : pushChain A _ (pushChain J _ z) = code p.swap • pushChain J _ z :=
    (h.eigen.swap r) t (by norm_num) (by norm_num) k l
  have nz : code p - code p.swap ≠ 0 := sub_ne_zero.mpr (fun e => ne (code_injective e))
  have b := (cocycles H _ _).sub_mem (pull t m) (Submodule.smul_mem _ (code p.swap) m)
  refine ⟨_,Submodule.smul_mem _ (code p-code p.swap)⁻¹ b,?_,?_⟩
  · rw [map_smul,map_sub,← Homology.push_apply,k₁,smul_apply,map_smul,d]
    simpa [smul_eq_mul] using inv_mul_cancel₀ nz
  rw [map_smul,map_sub,← Homology.push_apply,k₂,smul_apply,map_smul,sub_self,smul_zero]

end QINilpotent.PaperII.Character
