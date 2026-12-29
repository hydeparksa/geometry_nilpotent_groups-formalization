module

public import QINilpotent.PaperII.PeriodicSeparation.Alternation

/-! A functional on the highest line which kills every lowering. The joint weights separate that line from the strictly lower words. -/
@[expose] public section
namespace QINilpotent.PaperII.PeriodicModel
open Module Set LieAlgebra
open Serre

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [DecidableEq ι]
    {A : Datum ι} {s : Chevalley K A L} {D : Pair K L} {o : ι} {i j : Node o}
    {d : ι → ℤ} {u v : Positive K A} {x y z a b : L} {n m : ℤ}
attribute [local instance 100] LieRing.ofAssociativeRing
variable [Fintype ι] [CharZero K] {r : Chevalley K (A.base o) L}

theorem highest_dual {W : Type*} [AddCommGroup W] [Module K W]
    (t : Chevalley K A (End K W)) (p : PositiveDatum A)
    {P : Submodule K W} (s : t.Simple P) {u : W} {w : ι → K}
    (m : u ∈ P) (n : u ≠ 0) (e : u ∈ t.eig w 0) (k : ∀ i, t.Y i u = 0) :
    ∃ φ : W →ₗ[K] K, φ u ≠ 0 ∧
      ∀ i z, z ∈ P → φ (t.X i z) = 0 ∧ φ (t.H i z) = w i * φ z := by
  let N := ⨆ d ∈ {d : ι → ℤ | 0 < d}, t.eig w d
  have a : Disjoint (t.eig w 0) N := (t.eig_independent p w).disjoint_biSup
    (x := 0) (y := {d | 0 < d}) (by exact lt_irrefl (0 : ι → ℤ))
  obtain ⟨φ,h,b⟩ := Submodule.exists_le_ker_of_notMem
    (show u ∉ N from fun l => n (Submodule.disjoint_def.mp a _ e l))
  have vanish {v : W} {d : ι → ℤ} (q : 0 < d) (l : v ∈ t.eig w d) : φ v = 0 :=
    b (Submodule.mem_iSup_of_mem d (Submodule.mem_iSup_of_mem q l))
  have gen := s.minimal (t.words u) (t.words_le m s.stable) (t.words_stable e k)
    ((Submodule.ne_bot_iff _).mpr ⟨u,t.words_self u,n⟩)
  refine ⟨φ,h,fun i z hz => ?_⟩
  replace hz := gen hz
  induction hz using Submodule.span_induction with
  | mem v l =>
    obtain ⟨d,q,g⟩ := t.words_eig e l
    constructor
    · exact vanish (add_pos_of_nonneg_of_pos q (lt_of_le_of_ne (unit_nonneg i)
        (Ne.symm (unit_ne i)))) (t.eig_next i g)
    rcases q.eq_or_lt with rfl|b
    · rw [t.mem_origin.mp g,map_smul,smul_eq_mul]
    rw [t.mem_eig.mp g,map_smul,vanish b g,smul_zero,mul_zero]
  | zero => simp
  | add v u _ _ h g => simp only [map_add,h.1,g.1,h.2,g.2,mul_add,add_zero,and_self]
  | smul a v _ h =>
    simp only [map_smul,h.1,h.2,smul_eq_mul,mul_zero,true_and]
    ring

end QINilpotent.PaperII.PeriodicModel
