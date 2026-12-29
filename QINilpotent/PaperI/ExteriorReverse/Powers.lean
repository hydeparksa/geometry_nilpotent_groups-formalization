module

public import QINilpotent.PaperI.ExteriorChain.Weights

/-! Each use of the reversed equation lowers the height by the length of
the exterior letter. Nilpotence moves the distinguished derivative past this equation. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Scaling Areas
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace L] [BorelSpace L] {ν : Measure L} [IsAddHaarMeasure ν]
    (H : Stratified e δ i c)
    {X Y : L} {u : Family e μ}
    {k N : ℕ} {a b d : ℝ} {Y' : ℕ → L} {z : ℕ → ℕ → Family e μ}

theorem reverse_powers (w : ℕ → Family e μ)
    (hb : 0 ≤ b)
    (first : High (Square μ) ν (D (stratifiedLaw H) Y (atHeight (b*k+1) (w 0))))
    (next : ∀ j, High (Square μ) ν
      (w (j+1) + atHeight b (D (stratifiedLaw H) X (w j)))) :
    ∃ B : ℕ, High (Square μ) ν ((D (stratifiedLaw H) Y ^ (B+1)) (atHeight 1 (w k))) := by
  let t (j : ℕ) := b*((k:ℝ)-j)+1
  have move (j : ℕ) (hj : j ≤ k) :
      ∃ B : ℕ, High (Square μ) ν ((D (stratifiedLaw H) Y ^ (B+1)) (atHeight (t j) (w j))) := by
    induction j with
    | zero =>
      refine ⟨0,?_⟩
      rw [zero_add,pow_one,show t 0 = b*k+1 by simp [t]]
      exact first
    | succ j ih =>
      obtain ⟨B,hB⟩ := ih (by omega)
      have hs := hB.pass_D (squareCosts μ) H X
      have n : 0 ≤ t (j+1) := by
        have h : ((j+1:ℕ):ℝ) ≤ k := by exact_mod_cast hj
        exact add_nonneg (mul_nonneg hb (sub_nonneg.mpr h)) zero_le_one
      have a := (next j).atHeight n
      rw [atHeight_add,atHeight_comp,show t (j+1)+b=t j by unfold t; push_cast; ring,
        atHeight_D] at a
      have h := (a.power_D (squareCosts μ) H Y (B+1+c)).sub (squareCosts μ) hs
      rw [map_add,add_sub_cancel_right,show B+1+c=B+c+1 by omega] at h
      exact ⟨B+c,h⟩
  have h := move k le_rfl
  rw [show t k=1 by simp [t]] at h
  exact h

omit [FiniteDimensional ℝ L] [BorelSpace L] [IsAddHaarMeasure ν] in
theorem reverse_scale (t : ℝ) (ht : t ≠ 0)
    (h : ∃ B : ℕ, High (Square μ) ν ((D (stratifiedLaw H) Y ^ (B+1)) (atHeight 1 (t • u)))) :
    ∃ B : ℕ, High (Square μ) ν ((D (stratifiedLaw H) Y ^ (B+1)) (atHeight 1 u)) := by
  obtain ⟨B,h⟩ := h
  have hh := h.smul (squareCosts μ) t⁻¹
  rw [atHeight_smul,map_smul,inv_smul_smul₀ ht] at hh
  exact ⟨B,hh⟩

end Exterior

end QINilpotent.PaperI
