module

public import QINilpotent.PaperII.Neutral.Spectrum

/-! Chains in non-positive directions are neutral modulo strictly lower weights. -/
@[expose] public section
namespace QINilpotent.PaperII.Neutral
open Module Forms Homology Cut Set
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {m n s : ℕ} {x y : L} {M N P : Submodule ℝ L}
    {C : Chain L n} {u : Fin n → L} {p : Fin s → L}
    {A : L →L[ℝ] L} {r t : ℝ} {w : Fin s → ℝ} {W : Submodule ℝ L}

def Below (A : L →L[ℝ] L) (N W : Submodule ℝ L) : Prop :=
  W ≤ Submodule.span ℝ {x | x ∈ N ∨ ∃ r < 0, x ∈ eig A r}

omit [FiniteDimensional ℝ L] in
theorem below_band (A : L →L[ℝ] L) : Below A (eig A 0) (band A (Iic 0)) := by
  apply band_le
  intro r hr x hx
  apply Submodule.subset_span
  rcases (show r ≤ 0 from hr).eq_or_lt with rfl|lt
  · exact .inl hx
  · exact .inr ⟨r,lt,hx⟩

theorem Below.decompose (hw : Below A N W) (hn : N ≤ eig A 0) (n : ℕ) :
    part W n ≤ part N n ⊔ levels A n (Iio 0) := by
  induction n with
  | zero => rw [part_zero N,top_sup_eq]; exact le_top
  | succ n ih =>
    apply part_generate hw
    intro x hx C hc
    obtain ⟨B,hB,D,hD,rfl⟩ := Submodule.mem_sup.mp (ih hc)
    rw [map_add]
    rcases hx with hx|⟨r,hr,hx⟩
    · have h := low_insert (hn hx) hD
      rw [zero_add] at h
      exact Submodule.add_mem_sup (insert_mem hx hB) h
    · have h := low_insert hx hD
      rw [add_zero] at h
      exact Submodule.mem_sup_right (Submodule.add_mem _
        (in_band (by rw [add_zero]; exact hr : r + 0 ∈ Iio (0 : ℝ))
          (weight_insert hx (part_neutral hn hB))) (low_mono hr.le A _ h))

end QINilpotent.PaperII.Neutral
