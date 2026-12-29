module

public import QINilpotent.PaperII.TraceCasimir.Torus

/-! Regard the generators as elements of the Lie algebra they generate. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L M N : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing M] [LieAlgebra K M] [LieRing N] [LieAlgebra K N]
    [DecidableEq ι] {A : Datum ι} {d e : ι → ℤ} {i j : ι} {x y : L}
namespace Chevalley
variable (s : Chevalley K A L)

def internal : Chevalley K A s.generated where
  X i := ⟨_,s.X_mem i⟩
  Y i := ⟨_,s.Y_mem i⟩
  H i := ⟨_,s.H_mem i⟩
  hh i j := Subtype.ext (s.hh i j)
  hx i j := Subtype.ext (s.hx i j)
  hy i j := Subtype.ext (s.hy i j)
  xy i j := by
    apply Subtype.ext
    have e := s.xy i j
    split <;> rename_i b
    · rw [ite_eq_left b] at e; exact e
    rw [ite_eq_right b] at e; exact e

theorem internal_generates : s.internal.generated = ⊤ := by
  let T := s.internal.generated
  have t : s.generated ≤ T.map s.generated.incl := by
    apply LieSubalgebra.lieSpan_le.mpr
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨_,s.internal.X_mem i,rfl⟩
    exact ⟨_,s.internal.Y_mem i,rfl⟩
  apply top_unique
  intro x _
  obtain ⟨y,m,e⟩ := t x.property
  have k : y = x := Subtype.ext e
  exact k ▸ m

theorem detect [CharZero K] [Fintype ι] [FiniteDimensional K L] (p : PositiveDatum A)
    (I : LieIdeal K s.generated) (t : ∀ i, s.internal.H i ∈ I → s.H i = 0)
    {x : s.generated} (h : x ∈ I) : x = 0 := by
  have a : ∀ i, I.mkQ (s.internal.H i) = 0 → s.internal.H i = 0 :=
    fun i e => Subtype.ext (t i (I.mkQ_eq_zero.mp e))
  exact s.internal.faithful I.mkQ p (fun _ => s.internal.torus_test p I.mkQ a)
    (by rw [internal_generates]; trivial) (I.mkQ_eq_zero.mpr h)

end Chevalley

end QINilpotent.PaperII.Serre
