module

public import QINilpotent.PaperI.EstimateFlux.Horizontal

/-! Paper I §§12–13. One invariant derivative can be passed through a
power of another at a loss of at most the step of the group. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Estimates

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace L] [BorelSpace L] {ν : Measure L} [IsAddHaarMeasure ν]
    {P : (ℕ → Ω → ℝ) → Prop} (C : Costs P) (H : Stratified e δ i c)
    {X Y : L} {u : Family e μ}

include C

theorem High.power_D (h : High P ν u) (X : L) (n : ℕ) :
    High P ν ((D (stratifiedLaw H) X ^ n) u) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact ih.derivative C H X

theorem High.extend_D {k m : ℕ} (h : High P ν ((D (stratifiedLaw H) X ^ k) u))
    (hm : k ≤ m) : High P ν ((D (stratifiedLaw H) X ^ m) u) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm,pow_add,mul_apply_eq_comp]
  exact h.power_D C H X j

theorem High.pass_stage {k p n : ℕ} (h : High P ν ((D (stratifiedLaw H) X ^ k) u))
    (hy : Y ∈ H.central.stage p) (eql : p+n = c) :
    High P ν ((D (stratifiedLaw H) X ^ (k+n)) (D (stratifiedLaw H) Y u)) := by
  induction n generalizing p Y k u with
  | zero =>
    rw [Nat.add_zero] at eql
    rw [eql,H.central.stop,Submodule.mem_bot] at hy
    rw [hy,map_zero,LinearMap.zero_apply,map_zero]
    exact .zero C _
  | succ n ih =>
    induction k generalizing u with
    | zero =>
      rw [pow_zero,one_apply_eq_self] at h
      exact (h.derivative C H Y).power_D C H _ _
    | succ k ik =>
      have ad := ih h (H.central.lower X hy) (by omega)
      have hd := h
      rw [pow_succ,mul_apply_eq_comp] at hd
      have hyx := ik hd
      have comm : D (stratifiedLaw H) X (D (stratifiedLaw H) Y u) =
          D (stratifiedLaw H) (e.ad X Y) u + D (stratifiedLaw H) Y (D (stratifiedLaw H) X u) := by
        rw [D_bracket H,sub_add_cancel]
      rw [show k+1+(n+1) = k+1+n+1 by omega,pow_succ,mul_apply_eq_comp,comm,map_add]
      rw [show k+(n+1) = k+1+n by omega] at hyx
      exact ad.add C hyx

theorem High.pass_D {k : ℕ} (h : High P ν ((D (stratifiedLaw H) X ^ k) u)) (Y : L) :
    High P ν ((D (stratifiedLaw H) X ^ (k+c)) (D (stratifiedLaw H) Y u)) :=
  h.pass_stage C H (p := 0) (by rw [H.central.start]; exact Submodule.mem_top) (by omega)

theorem High.nilpotent_derivative (h : ∃ k : ℕ, High P ν ((D (stratifiedLaw H) X ^ k) u))
    (Y : L) : ∃ k : ℕ, High P ν ((D (stratifiedLaw H) X ^ k) (D (stratifiedLaw H) Y u)) := by
  obtain ⟨k,h⟩ := h
  exact ⟨k+c,h.pass_D C H Y⟩

end Estimates

end QINilpotent.PaperI
