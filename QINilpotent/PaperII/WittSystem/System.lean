module

public import QINilpotent.PaperII.WittSystem.Pattern

/-! Induction data for a simple system in a subspace of the fixed matrix space. The additional vector of non-zero square is used only to prove generation. -/
@[expose] public section
namespace QINilpotent.PaperII.Witt
open Module Set LieAlgebra
open Matrix Serre OrthogonalModel
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing
variable {I : Type*} [DecidableEq I] [Fintype I] {s : Signs ℂ I}
    {a b u v w z x y : I → ℂ} {X Y : Matrix I I ℂ} {P Q : Submodule ℂ (I → ℂ)}
    {B : LieSubalgebra ℂ (Matrix I I ℂ)}
variable {J : Type*} [DecidableEq J] {d : Pattern J}

structure Supported (s : Signs ℂ I) (P : Submodule ℂ (I → ℂ)) (X : Matrix I I ℂ) : Prop where
  skew : X ∈ s.skews
  kill : ∀ x, Perp s x P → X *ᵥ x = 0

omit [DecidableEq I] in
theorem supported_wedge (s : Signs ℂ I) (p : u ∈ P) (q : v ∈ P) :
    Supported s P (s.wedge u v) :=
  ⟨s.wedge_skew _ _,fun _ t => perp_wedge t p q⟩

omit [DecidableEq I] in
theorem Supported.mono (m : Supported s P X) (p : P ≤ Q) : Supported s Q X :=
  ⟨m.skew,fun x t => m.kill x (fun y b => t y (p b))⟩

omit [DecidableEq I] in
theorem Supported.scalar (m : Supported s P X) (c : ℂ) : Supported s P (c • X) := by
  refine ⟨s.skews.smul_mem c m.skew,fun x p => ?_⟩
  rw [Matrix.smul_mulVec,m.kill _ p,smul_zero]

structure System (d : Pattern J) (s : Signs ℂ I) (a b : I → ℂ) (P : Submodule ℂ (I → ℂ)) where
  r : Chevalley ℂ d.A (Matrix I I ℂ)
  plane : Plane s a b
  left : a ∈ P
  right : b ∈ P
  middle : ∃ w ∈ P, s.form w w ≠ 0 ∧ Across s a b w
  regular : ∀ i, r.H i ≠ 0
  X : ∀ i, Supported s P (r.X i)
  Y : ∀ i, Supported s P (r.Y i)
  ht : ∀ i, r.H i *ᵥ a = -(d.mark i : ℂ) • a
  hb : ∀ i, r.H i *ᵥ b = (d.mark i : ℂ) • b
  top : ∀ i, r.Y i *ᵥ a = 0
  bot : ∀ i, r.X i *ᵥ b = 0
  tx : ∀ i, ⁅s.wedge b a,r.X i⁆ = -(d.first i : ℂ) • r.X i
  ty : ∀ i, ⁅s.wedge b a,r.Y i⁆ = (d.first i : ℂ) • r.Y i
  full : Full s r.generated P

namespace System
variable (f : System d s a b P)

theorem H (i : J) : Supported s P (f.r.H i) := by
  rw [← show ⁅f.r.X i,f.r.Y i⁆ = f.r.H i by rw [f.r.xy,ite_eq_left rfl]]
  refine ⟨s.kk (f.X i).skew (f.Y i).skew,fun x p => ?_⟩
  rw [Ring.lie_def,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    (f.X i).kill _ p,(f.Y i).kill _ p,Matrix.mulVec_zero,Matrix.mulVec_zero,sub_zero]

theorem ordinary (f : System d s a b ⊤) : f.r.generated.toSubmodule = s.skews := by
  refine le_antisymm ?_ (full_top f.full)
  change f.r.generated ≤ s.algebra
  apply LieSubalgebra.lieSpan_le.mpr
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact (f.X i).skew
  exact (f.Y i).skew

end System

end QINilpotent.PaperII.Witt
