module

public import QINilpotent.PaperII.RealExtension.Form

/-! Every skew matrix of the complex model acts by a derivation on the complexified target. First extend a real derivation and then use the two real components of the matrix. -/
@[expose] public section
namespace QINilpotent.PaperII.RealLayers
open Module Set LieAlgebra
open Serre PeriodicModel
open scoped TensorProduct

variable {L M : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
    {D : Pair ℝ L} {P : Submodule ℝ L} {θ : D.P →ₗ[ℝ] M}
    {x y a b : L} {u v : M} {n m : ℕ}
variable {N : Type*} [LieRing N] [LieAlgebra ℂ N] [LieAlgebra ℝ N] [IsScalarTower ℝ ℂ N]
    {C : Pair ℂ N} {i : L →ₗ⁅ℝ⁆ N}
namespace RealForm
variable (f : RealForm D C i)

theorem real_action (c : Compatible θ) (m : a ∈ D.k) :
    ∃ U, Acts (f.extendMap θ) (i a) U := by
  obtain ⟨F,t⟩ := c a m
  refine ⟨extend F,f.even a m,?_⟩
  let T : End ℂ C.P := (ad ℂ N (i a)).restrict (fun _ q => C.kp (f.even a m) q)
  have e (x : D.P) : f.extendMap θ (T (f.includeP x)) = extend F (f.extendMap θ (f.includeP x)) := by
    have r : T (f.includeP x) = f.includeP ⟨⁅a,x.val⁆,D.kp m x.property⟩ :=
      Subtype.ext (i.map_lie _ _).symm
    rw [r,extend_original,extend_original,extend_real,t]
  intro X
  change f.extendMap θ (T X) = extend F (f.extendMap θ X)
  rw [← f.decompose X,map_sub T,map_smul T,map_sub (f.extendMap θ),
    map_smul (f.extendMap θ),e,e,map_sub (f.extendMap θ),map_smul (f.extendMap θ),
    map_sub (extend F),map_smul (extend F)]

theorem complex_action (c : Compatible θ) {A : N} (m : A ∈ C.k) :
    ∃ U, Acts (f.extendMap θ) A U := by
  obtain ⟨U,p⟩ := f.real_action c (f.re_even _ m)
  obtain ⟨V,q⟩ := f.real_action c (f.re_even _ (C.k.smul_mem Complex.I m))
  have g : Acts (f.extendMap θ) (i (f.re A) - Complex.I • i (f.re (Complex.I • A)))
      (U - Complex.I • V) := by
    refine ⟨C.k.sub_mem p.mem (C.k.smul_mem _ q.mem),?_⟩
    intro X
    change _ = U _ - Complex.I • V _
    rw [← p.on_first,← q.on_first,← map_smul (f.extendMap θ),← map_sub (f.extendMap θ)]
    apply congrArg (f.extendMap θ)
    apply Subtype.ext
    change ⁅i (f.re A) - Complex.I • i (f.re (Complex.I • A)),X.val⁆ =
      ⁅i (f.re A),X.val⁆ - Complex.I • ⁅i (f.re (Complex.I • A)),X.val⁆
    rw [sub_lie,smul_lie]
  rw [f.split] at g
  exact ⟨_,g⟩

end RealForm

end QINilpotent.PaperII.RealLayers
