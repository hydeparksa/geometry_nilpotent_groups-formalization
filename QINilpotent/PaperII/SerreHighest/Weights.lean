module

public import QINilpotent.PaperII.SimpleSystem.Highest

/-! The weights counted from a highest vector are separated by the Cartan matrix, with no dimension assumption on the module. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L M N : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing M] [LieAlgebra K M] [LieRing N] [LieAlgebra K N]
    [DecidableEq ι] {A : Datum ι} {d e : ι → ℤ} {i j : ι} {x y : L}
variable {W : Type*} [AddCommGroup W] [Module K W]
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Chevalley
variable (s : Chevalley K A L) (t : Chevalley K A (End K W)) {P : Submodule K W}
variable {u v w : W} {wt : ι → K} {n : ℕ}
variable [Fintype ι]

noncomputable def eig (wt : ι → K) (d : ι → ℤ) :=
  ⨅ i, (t.H i).eigenspace (wt i + (mark A i d : K))

theorem mem_eig : u ∈ t.eig wt d ↔ ∀ i, t.H i u = (wt i + (mark A i d : K)) • u := by
  simp only [eig,Submodule.mem_iInf,End.mem_eigenspace_iff]

theorem mem_origin : u ∈ t.eig wt 0 ↔ ∀ i, t.H i u = wt i • u := by
  simp [mem_eig,mark]

theorem eig_next (i : ι) (h : u ∈ t.eig wt d) : t.X i u ∈ t.eig wt (d + unit i) := by
  rw [mem_eig] at h ⊢
  intro j
  have e := DFunLike.congr_fun (t.hx j i) u
  rw [Ring.lie_def,LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    h,map_smul,LinearMap.smul_apply] at e
  rw [mark_add,mark_unit,Int.cast_add,← add_assoc,add_smul,add_comm]
  exact sub_eq_iff_eq_add.mp e

theorem eig_independent [CharZero K] (p : PositiveDatum A) (wt : ι → K) :
    iSupIndep (t.eig wt) := by
  have c (i j) : Commute (t.H i) (t.H j) := by
    have e := t.hh i j
    rw [Ring.lie_def,sub_eq_zero] at e
    exact e
  have z := End.independent_iInf_maxGenEigenspace_of_forall_mapsTo t.H (fun i j =>
    End.mapsTo_maxGenEigenspace_of_comm (c j i))
  have g : Function.Injective (fun d j => wt j + (mark A j d : K)) :=
    fun d e h => p.injective K (funext fun i => add_left_cancel (congrFun h i))
  exact (z.comp g).mono (fun d => iInf_mono fun _ => End.eigenspace_le_maxGenEigenspace)

end Chevalley

end QINilpotent.PaperII.Serre
