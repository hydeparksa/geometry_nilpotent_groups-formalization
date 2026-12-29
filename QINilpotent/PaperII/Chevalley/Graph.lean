module

public import QINilpotent.PaperII.Chevalley.Faithful

/-! Simultaneously evaluating the simple generators gives a Lie subalgebra of the product. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L M N : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing M] [LieAlgebra K M] [LieRing N] [LieAlgebra K N]
    [DecidableEq ι] {A : Datum ι} {d e : ι → ℤ} {i j : ι} {x y : L}
namespace Chevalley
variable (s : Chevalley K A L)
variable (t : Chevalley K A M)

def pair : Chevalley K A (L × M) where
  X i := (s.X i,t.X i)
  Y i := (s.Y i,t.Y i)
  H i := (s.H i,t.H i)
  hh i j := Prod.ext (s.hh i j) (t.hh i j)
  hx i j := Prod.ext (s.hx i j) (t.hx i j)
  hy i j := Prod.ext (s.hy i j) (t.hy i j)
  xy i j := by
    change (⁅s.X i,s.Y j⁆,⁅t.X i,t.Y j⁆) = _
    rw [s.xy,t.xy]
    split <;> rfl

abbrev graph := (s.pair t).generated

def first : s.graph t →ₗ⁅K⁆ L := (LieHom.fst K L M).comp (s.graph t).incl
def second : s.graph t →ₗ⁅K⁆ M := (LieHom.snd K L M).comp (s.graph t).incl

theorem first_onto (g : s.generated = ⊤) : Function.Surjective (s.first t) := by
  apply (s.first t).range_eq_top.mp
  apply top_unique
  rw [← g,generated,LieSubalgebra.lieSpan_le]
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact ⟨⟨_,(s.pair t).X_mem i⟩,rfl⟩
  exact ⟨⟨_,(s.pair t).Y_mem i⟩,rfl⟩

theorem torus_injective [Fintype ι] (h : LinearIndependent K s.H) (z : L × M)
    (m : z ∈ (s.pair t).torus) (k : LieHom.fst K L M z = 0) : z = 0 := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp m
  rw [map_sum] at k
  simp only [map_smul] at k
  have e := Fintype.linearIndependent_iff.mp h c k
  simp [e]

theorem first_injective [Fintype ι] [CharZero K] [FiniteDimensional K L] [FiniteDimensional K M]
    (p : PositiveDatum A) (h : LinearIndependent K s.H) : Function.Injective (s.first t) := by
  intro x y e
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply (s.pair t).faithful (LieHom.fst K L M) p (s.torus_injective t h)
    ((s.graph t).sub_mem x.property y.property)
  rw [map_sub]
  exact sub_eq_zero.mpr e

end Chevalley

end QINilpotent.PaperII.Serre
