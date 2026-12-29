module

public import QINilpotent.PaperII.RealExtension.Linear

/-! Real and imaginary parts of the even and odd matrices. These suffice to compare the complex generating map with its real restriction. -/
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

structure RealForm (D : Pair ℝ L) (C : Pair ℂ N) (i : L →ₗ⁅ℝ⁆ N) where
  re : N →ₗ[ℝ] L
  real : ∀ x, re (i x) = x
  imaginary : ∀ x, re (Complex.I • i x) = 0
  split : ∀ X, i (re X) - Complex.I • i (re (Complex.I • X)) = X
  even : ∀ x ∈ D.k, i x ∈ C.k
  odd : ∀ x ∈ D.P, i x ∈ C.P
  re_even : ∀ X ∈ C.k, re X ∈ D.k
  re_odd : ∀ X ∈ C.P, re X ∈ D.P

namespace RealForm
variable (f : RealForm D C i)

def includeP (x : D.P) : C.P := ⟨i x.val,f.odd x.val x.property⟩

noncomputable def project : C.P →ₗ[ℝ] D.P :=
  (f.re.comp (C.P.subtype.restrictScalars ℝ)).codRestrict D.P (fun x => f.re_odd _ x.property)

theorem project_real (x : D.P) : f.project (f.includeP x) = x :=
  Subtype.ext (f.real _)

theorem project_imaginary (x : D.P) : f.project (Complex.I • f.includeP x) = 0 :=
  Subtype.ext (f.imaginary _)

theorem decompose (X : C.P) :
    f.includeP (f.project X) - Complex.I • f.includeP (f.project (Complex.I • X)) = X :=
  Subtype.ext (f.split _)

noncomputable def extendMap (θ : D.P →ₗ[ℝ] M) : C.P →ₗ[ℂ] Complexified M :=
  complexPart (realIn.toLinearMap.comp (θ.comp f.project))

theorem extend_original (θ : D.P →ₗ[ℝ] M) (x : D.P) :
    f.extendMap θ (f.includeP x) = realIn (θ x) := by
  rw [extendMap,complexPart_apply]
  simp only [LinearMap.comp_apply,project_real,project_imaginary,map_zero,smul_zero,sub_zero]
  rfl

theorem generated (h : LieSubalgebra.lieSpan ℝ M (range θ) = ⊤) :
    LieSubalgebra.lieSpan ℂ (Complexified M) (range (f.extendMap θ)) = ⊤ := by
  apply generates h
  rintro _ ⟨x,rfl⟩
  exact ⟨_,f.extend_original θ x⟩

end RealForm

end QINilpotent.PaperII.RealLayers
