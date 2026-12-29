module

public import QINilpotent.PaperII.Chevalley.PositiveDatum

/-! Any ideal meeting the torus trivially has zero intersection with each signed component. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L M N : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing M] [LieAlgebra K M] [LieRing N] [LieAlgebra K N]
    [DecidableEq ι] {A : Datum ι} {d e : ι → ℤ} {i j : ι} {x y : L}
namespace Chevalley
variable (s : Chevalley K A L)
variable [Fintype ι] [CharZero K] [FiniteDimensional K L]
variable (f : L →ₗ⁅K⁆ M)

theorem kernel_half (p : PositiveDatum A) (c : ∀ z ∈ s.torus, f z = 0 → z = 0)
    {d : ι → ℤ} {x : L} (h : x ∈ s.half d) (k : f x = 0) : x = 0 := by
  by_cases z : d = 0
  · rw [z,s.half_zero] at h
    exact c x h k
  rw [half,ite_eq_right z] at h
  by_cases b : piece K s.X d = ⊥
  · rwa [b,Submodule.mem_bot] at h
  obtain ⟨i,t⟩ := p.descent z (piece_nonneg b)
  apply s.no_lowest t h
  exact kernel_half p c (s.opposite i h) (by rw [f.map_lie,k,lie_zero])
termination_by (height d).toNat
decreasing_by
  have n := height_pos b
  have r : height (d - unit i) = height d - 1 := by
    rw [height,Pi.sub_def,Finset.sum_sub_distrib]
    exact congrArg (height d - ·) (height_unit i)
  rw [r]
  omega

theorem kernel_signed (p : PositiveDatum A) (c : ∀ z ∈ s.torus, f z = 0 → z = 0)
    (h : x ∈ s.signed d) (k : f x = 0) : x = 0 := by
  rcases s.signed_cases h with m|m
  · exact s.kernel_half f p c m k
  exact s.swap.kernel_half f p (by rw [s.swap_torus]; exact c) m k

end Chevalley

end QINilpotent.PaperII.Serre
