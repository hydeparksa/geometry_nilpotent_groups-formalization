module

public import QINilpotent.PaperII.QuotientModel.Action

/-! The simple commutators in the target propagate by generation. Only the marked entries of the extra row have to be checked anew. -/
@[expose] public section
namespace QINilpotent.PaperII.RealLayers
open Module Set LieAlgebra
open Serre PeriodicModel
open LieAlgebra.SemiDirectSum

variable {K ι N W : Type*} [Field K] [DecidableEq ι] {A : Datum ι} {o : ι}
    [LieRing N] [LieAlgebra K N] [LieRing W] [LieAlgebra K W]
    {C : Pair K N} {r : Chevalley K (A.base o) N} {z : N}
    {ψ : C.P →ₗ[K] W} {F : Node o → LieDerivation K W W}
    {h : PeriodicModel.Highest C r z} {a b : N} {U V : LieDerivation K W W}

structure Target (h : PeriodicModel.Highest C r z) (ψ : C.P →ₗ[K] W)
    (F : Node o → LieDerivation K W W) : Prop where
  generated : LieSubalgebra.lieSpan K W (range ψ) = ⊤
  lowering : ∀ i, Acts ψ (r.X i) (F i)
  row : ∀ i : Node o, A.bond i.val o ≠ 0 →
    iter (ψ ⟨z,h.mem⟩) (A.bond o i.val) (F i (ψ ⟨z,h.mem⟩)) = 0

def action (K W : Type*) [Field K] [LieRing W] [LieAlgebra K W] :
    LieDerivation K W W →ₗ⁅K⁆ LieDerivation K W W := LieHom.id

def letters (h : PeriodicModel.Highest C r z) (ψ : C.P →ₗ[K] W)
    (F : Node o → LieDerivation K W W) : ι → W ⋊⁅action K W⁆ LieDerivation K W W :=
  insertAt o (inl _ (ψ ⟨z,h.mem⟩)) (fun i => inr _ (F i))

namespace Target
variable (t : Target h ψ F) (e : Layers C r z)
include t

theorem ordinary [CharZero K] [FiniteDimensional K N] : Satisfies (A.base o) F := by
  intro i j b
  have p := (t.lowering i).power (t.lowering j) ((A.base o).bond i j + 1)
  rw [r.serreX h.regular i j b] at p
  exact p.zero t.generated

include e in
theorem column (i : Node o) :
    ((F i).toLinearMap ^ (A.bond i.val o + 1)) (ψ ⟨z,h.mem⟩) = 0 := by
  obtain ⟨y,a,b⟩ := (t.lowering i).iterate (A.bond i.val o + 1) ⟨z,h.mem⟩
  have g := congrArg e.evaluation.map (serre K A i.val o i.property)
  rw [map_iter,e.old_generator,e.new_generator,map_zero] at g
  rw [← b,show y = 0 from Subtype.ext (a.trans g),map_zero]

variable [CharZero K] [FiniteDimensional K N]

theorem full_row (i : Node o) :
    iter (ψ ⟨z,h.mem⟩) (A.bond o i.val) (F i (ψ ⟨z,h.mem⟩)) = 0 := by
  by_cases a : A.bond i.val o = 0
  · rw [A.zero _ _ a,iter_zero,← (t.lowering i).on_first]
    exact (congrArg ψ (Subtype.ext (h.unmarked a))).trans (map_zero ψ)
  exact t.row i a

include e in
theorem relations : Satisfies A (letters h ψ F) := by
  intro i j b
  rcases node_cases o i with rfl|⟨i,rfl⟩ <;> rcases node_cases o j with rfl|⟨j,rfl⟩
  · exact (b rfl).elim
  · rw [letters,PeriodicModel.insert_self,insert_old,left_power]
    change -inl _ (iter _ _ (F j _)) = _
    rw [t.full_row,map_zero,neg_zero]
  · rw [letters,insert_old,PeriodicModel.insert_self,right_power]
    change inl _ (((F i).toLinearMap ^ _) _) = _
    rw [t.column e,map_zero]
  rw [letters,insert_old,insert_old,← map_iter]
  have z := t.ordinary i j (fun q => b (congrArg Subtype.val q))
  exact (congrArg (inr (action K W)) z).trans (map_zero _)

end Target

end QINilpotent.PaperII.RealLayers
