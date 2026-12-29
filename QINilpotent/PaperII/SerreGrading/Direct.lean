module

public import QINilpotent.PaperII.SerreGrading.Labels
public import Mathlib.LinearAlgebra.Eigenspace.Pi

/-! The word spaces form a direct sum, detected by the commuting letter counts. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {i j k : ι} {x y z : L} {n m : ℕ} {a b : ℤ}
    {A : Datum ι}
    {u v w : Positive K A} {D : LieDerivation K (Positive K A) (Positive K A)}
    [DecidableEq ι] {d e f : ι → ℤ}
variable [Fintype ι]

omit [Fintype ι] in
theorem total (K : Type*) [Field K] (A : Datum ι) : (⨆ d, slice K A d) = ⊤ := by
  let S := ⨆ d, slice K A d
  apply top_unique
  intro u _
  refine Serre.induction (fun x => x ∈ S)
    (fun i => Submodule.mem_iSup_of_mem (unit i) (letter_mem K (gen K A) i))
    S.zero_mem (fun _ _ => S.add_mem) (fun t _ => S.smul_mem t) ?_ u
  intro x y hx hy
  refine Submodule.iSup_induction (slice K A) (motive := fun z => ⁅z,y⁆ ∈ S) hx
    ?_ (by rw [zero_lie]; exact S.zero_mem) (fun a b ha hb => by
      rw [add_lie]; exact S.add_mem ha hb)
  intro d a ha
  refine Submodule.iSup_induction (slice K A) (motive := fun z => ⁅a,z⁆ ∈ S) hy
    (fun e _ hb => Submodule.mem_iSup_of_mem (d+e) (piece_lie ha hb))
    (by rw [lie_zero]; exact S.zero_mem) (fun b c hb hc => by
      rw [lie_add]; exact S.add_mem hb hc)

omit [Fintype ι] in
theorem by_degree (P : Positive K A → Prop) (h : ∀ d, ∀ x ∈ slice K A d, P x)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y)) (x : Positive K A) : P x :=
  Submodule.iSup_induction (slice K A) (motive := P) (by rw [total]; trivial) h zero add

theorem grading_commute (K : Type*) [Field K] (A : Datum ι) (r s : ι → K) :
    Commute (grading K A r).toLinearMap (grading K A s).toLinearMap := by
  apply LinearMap.ext
  refine by_degree (fun u => grading K A r (grading K A s u) =
    grading K A s (grading K A r u)) ?_ (by simp) ?_
  · intro d u h
    rw [graded s h,graded r h,map_smul,map_smul,graded r h,graded s h,smul_comm]
  · intro x y hx hy
    rw [map_add,map_add,map_add,map_add,hx,hy]

theorem direct [CharZero K] (A : Datum ι) : iSupIndep (slice K A) := by
  let f : ι → End K (Positive K A) := fun i => (grading K A (Pi.single i 1)).toLinearMap
  have h := End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f (fun i j =>
    End.mapsTo_maxGenEigenspace_of_comm (grading_commute K A _ _))
  have g : Function.Injective (fun d : ι → ℤ => fun i => (d i : K)) :=
    fun d e h => funext (fun i => Int.cast_injective (α := K) (congrFun h i))
  refine (h.comp g).mono (fun d => le_iInf fun i => ?_)
  exact le_trans (fun x hx => End.mem_eigenspace_iff.mpr (counted i hx))
    End.eigenspace_le_maxGenEigenspace

end QINilpotent.PaperII.Serre
