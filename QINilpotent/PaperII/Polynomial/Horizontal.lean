module

public import QINilpotent.PaperII.Polynomial.WeakFrame

/-! A derivative in weight j costs j horizontal letters. Its
coefficient in a constant derivative has degree at most j minus
one. The change of frame thus preserves the order bound. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module MeasureTheory Measure Filter Topology Set Metric
open scoped ContDiff

open FiniteType

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    (H : Stratified e D i c) {Ω : Set G} {F : Functional e Ω} {n j : ℕ}

theorem commutator (x y : L) (F : Functional e Ω) :
    weakField (stratifiedLaw H) Ω (e.ad x y) F =
      weakField (stratifiedLaw H) Ω x (weakField (stratifiedLaw H) Ω y F) -
      weakField (stratifiedLaw H) Ω y (weakField (stratifiedLaw H) Ω x F) := by
  have eq : bracket H.triangular x y = e.ad x y := (ExpChart.ad_deriv_apply H.smooth x y).deriv
  rw [← eq,← weakField_bracket]
  rfl

omit [FiniteDimensional ℝ L] in
theorem horizontal_step (h : killed (horizontal (stratifiedLaw H) Ω i) n F) (v : V) :
    killed (horizontal (stratifiedLaw H) Ω i) (n-1) (weakField (stratifiedLaw H) Ω (i v) F) := by
  cases n with
  | zero => rw [h.eq_zero,map_zero]; exact killed.zero _ _
  | succ n => exact h.step v

theorem stratum_step (h : killed (horizontal (stratifiedLaw H) Ω i) n F)
    {x : L} (hx : x ∈ stratum e i j) :
    killed (horizontal (stratifiedLaw H) Ω i) (n-(j+1)) (weakField (stratifiedLaw H) Ω x F) := by
  induction j generalizing x F n with
  | zero =>
    rw [stratum] at hx
    obtain ⟨v,rfl⟩ := hx
    exact horizontal_step H h v
  | succ j ih =>
    rw [stratum] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v,y,hy,rfl⟩ := hx
      rw [commutator H]
      apply killed.sub
      · simpa only [Nat.sub_sub] using horizontal_step H (ih h hy) v
      · simpa only [Nat.sub_sub,Nat.add_comm 1 (j+1)] using ih (horizontal_step H h v) hy
    | zero => rw [map_zero,LinearMap.zero_apply]; exact killed.zero _ _
    | add x y _ _ a b => rw [map_add,LinearMap.add_apply]; exact a.add b
    | smul r x _ k =>
      intro w hw
      rw [map_smul,LinearMap.smul_apply,LinearMap.map_smul_of_tower,k w hw,smul_zero]

theorem ordinary_bound (h : killed (horizontal (stratifiedLaw H) Ω i) n F) :
    killed (weakOrd e Ω) n F := by
  induction n using Nat.strong_induction_on generalizing F with
  | ind n ih =>
    cases n with
    | zero => rw [h.eq_zero]; exact killed.zero _ _
    | succ n =>
      apply convert_step H
      intro j v hv
      apply ih (n-j) (by omega)
      simpa only [Nat.succ_sub_succ_eq_sub] using stratum_step H h hv

variable [MeasurableSpace L] [BorelSpace L]

theorem polynomial_horizontal (ν : Measure L) [IsAddHaarMeasure ν]
    (ho : IsOpen Ω) (hc : IsConnected Ω)
    (h : killed (horizontal (stratifiedLaw H) Ω i) n F) :
    ∃ p, Poly n p ∧ Represents ν F p :=
  polynomial_ordinary ν ho hc (ordinary_bound H h)

end QINilpotent.PaperII.Weak
