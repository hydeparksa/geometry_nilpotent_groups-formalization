module

public import QINilpotent.PaperII.WittCoordinates.Line

/-! The three-dimensional initial system. Its single coroot has label two on the highest line. -/
@[expose] public section
namespace QINilpotent.PaperII.Witt
open Module Set LieAlgebra
open Matrix Serre OrthogonalModel
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing
variable {I : Type*} [DecidableEq I] [Fintype I] {s : Signs ℂ I}
    {a b u v w z x y : I → ℂ} {X Y : Matrix I I ℂ} {P Q : Submodule ℂ (I → ℂ)}
    {B : LieSubalgebra ℂ (Matrix I I ℂ)}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {e f : V}

def singlePattern : Pattern Unit where
  A := ⟨fun _ _ => 0,fun _ _ => id⟩
  mark _ := 2
  first _ := 1
  binary _ := .inr rfl
  support _ := by norm_num
  marked := ⟨(),by decide⟩

def singleRoot (t : ‖e‖ = 1) : Roots singlePattern e where
  α _ := e
  unit := t
  independent := linearIndependent_unique_iff.mpr (by
    intro z; rw [z,norm_zero] at t; exact zero_ne_one t)
  span := Submodule.subset_span ⟨(),rfl⟩
  cartan i j := by
    rw [real_inner_self_eq_norm_sq,Datum.entry,ite_eq_left (Subsingleton.elim _ _),
      Int.cast_ofNat,mul_comm]
  first _ := by rw [real_inner_self_eq_norm_sq,t]; norm_num [singlePattern]
  label _ := by rw [real_inner_self_eq_norm_sq]; simp [singlePattern,mul_comm]

structure Short (s : Signs ℂ I) (a b w : I → ℂ) : Prop where
  plane : Plane s a b
  perp : Across s a b w
  unit : s.form w w = 1

namespace Short
variable (h : Short s a b w)

noncomputable def simple (h : Short s a b w) : Chevalley ℂ singlePattern.A (Matrix I I ℂ) where
  X _ := s.wedge b w
  Y _ := (2:ℂ) • s.wedge w a
  H _ := (-2:ℂ) • s.wedge b a
  hh _ _ := lie_self _
  hx i j := by
    rw [Datum.entry,ite_eq_left (Subsingleton.elim _ _),Int.cast_ofNat,smul_lie,
      h.plane.lower h.perp,neg_smul,smul_neg,neg_neg]
  hy i j := by
    rw [Datum.entry,ite_eq_left (Subsingleton.elim _ _),Int.cast_ofNat,smul_lie,lie_smul,
      h.plane.raise h.perp,neg_smul]
  xy i j := by
    rw [ite_eq_left (Subsingleton.elim _ _),lie_smul,h.plane.link h.perp h.perp h.unit,
      s.wedge_self,zero_sub,smul_neg,neg_smul]

theorem full (h : Short s a b w) :
    Full s h.simple.generated (enlarge a b (Submodule.span ℂ {w})) := by
  apply enlarge_full (single_full _ _ _)
  · exact (h.simple.generated.toSubmodule.smul_mem_iff
      (neg_ne_zero.mpr (two_ne_zero (α := ℂ)))).mp (h.simple.H_mem ())
  · intro y p
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp p
    rw [s.wedge_smul]
    apply h.simple.generated.smul_mem
    exact swap_mem ((h.simple.generated.toSubmodule.smul_mem_iff
      (two_ne_zero (α := ℂ))).mp (h.simple.Y_mem ()))
  intro y p
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp p
  rw [s.wedge_smul]
  exact h.simple.generated.smul_mem t (h.simple.X_mem ())

end Short

end QINilpotent.PaperII.Witt
