module

public import QINilpotent.PaperII.SerreRoots.Block

/-! The simple commutator relations. No non-triviality or Serre relations are imposed on the image of the generators. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L M N : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing M] [LieAlgebra K M] [LieRing N] [LieAlgebra K N]
    [DecidableEq ι] {A : Datum ι} {d e : ι → ℤ} {i j : ι} {x y : L}

structure Chevalley (K : Type*) [Field K] (A : Datum ι) (L : Type*)
    [LieRing L] [LieAlgebra K L] where
  X : ι → L
  Y : ι → L
  H : ι → L
  hh : ∀ i j, ⁅H i,H j⁆ = 0
  hx : ∀ i j, ⁅H i,X j⁆ = (A.entry i j : K) • X j
  hy : ∀ i j, ⁅H i,Y j⁆ = -((A.entry i j : K) • Y j)
  xy : ∀ i j, ⁅X i,Y j⁆ = if i = j then H i else 0

namespace Chevalley
variable (s : Chevalley K A L)

theorem yx (i j : ι) : ⁅s.Y i,s.X j⁆ = if i = j then -s.H i else 0 := by
  rw [← lie_skew,s.xy]
  by_cases n : i = j
  · subst j; simp
  simp [n,Ne.symm n]

def swap : Chevalley K A L where
  X := s.Y
  Y := s.X
  H i := -s.H i
  hh i j := by rw [neg_lie,lie_neg,s.hh,neg_zero,neg_zero]
  hx i j := by rw [neg_lie,s.hy,neg_neg]
  hy i j := by rw [neg_lie,s.hx]
  xy := s.yx

theorem triple (i : ι) (h : s.H i ≠ 0) : IsSl2Triple (s.H i) (s.X i) (s.Y i) where
  h_ne_zero := h
  lie_e_f := by rw [s.xy,ite_eq_left rfl]
  lie_h_e_nsmul := by simp [s.hx,Datum.entry,two_smul]
  lie_h_f_nsmul := by simp [s.hy,Datum.entry,two_smul]

def generated := LieSubalgebra.lieSpan K L (range s.X ∪ range s.Y)

theorem X_mem (i : ι) : s.X i ∈ s.generated := LieSubalgebra.subset_lieSpan (.inl ⟨i,rfl⟩)
theorem Y_mem (i : ι) : s.Y i ∈ s.generated := LieSubalgebra.subset_lieSpan (.inr ⟨i,rfl⟩)
theorem H_mem (i : ι) : s.H i ∈ s.generated := by
  have t := s.generated.lie_mem (s.X_mem i) (s.Y_mem i)
  rwa [s.xy,ite_eq_left rfl] at t

def torus := Submodule.span K (range s.H)

theorem H_mem_torus (i : ι) : s.H i ∈ s.torus := Submodule.subset_span ⟨i,rfl⟩

@[simp] theorem swap_torus : s.swap.torus = s.torus := by
  apply le_antisymm <;> apply Submodule.span_le.mpr <;> rintro _ ⟨i,rfl⟩
  · exact s.torus.neg_mem (s.H_mem_torus i)
  change s.H i ∈ s.swap.torus
  simpa only [swap,neg_neg] using s.swap.torus.neg_mem (s.swap.H_mem_torus i)

end Chevalley

end QINilpotent.PaperII.Serre
