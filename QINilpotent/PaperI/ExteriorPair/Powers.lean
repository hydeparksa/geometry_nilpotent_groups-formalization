module

public import QINilpotent.PaperI.ExteriorPair.Read

/-! On the first pair read the passive coordinate with a length of two
thirds. On the second pair the choice 1/(1+σ) itself works at every
strictly larger target exponent. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Scaling Areas Transfer Powers Traces Transport Loops Ordered
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] (A : Ordered.Diagonal T ι) (j : ι)
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [FiniteDimensional ℝ L]
    (H : Stratified e δ i c) (v : Basis Bool ℝ V)
    {σ : DyadicLaw G} {S : Action G (Hilbert μ)}
    {u : Dual ℝ U → G → Hilbert μ} {m : Bool → U}
    (sys : Powers.System S e (fun j => i (v j)) m T u)
    [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    [FiniteDimensional ℝ U] (free : Geometry.Substitution H)
    (raw : RawRows e (fun j => i (v j)) u)
    (whole : ∀ l, ∀ b : ℝ, 1/3 < b → Ray e u (i (v l)) (A.x j) b)
    (zero : m false ∈ both A j)
include H sys hν free raw whole zero

theorem passive_power (mark : m true = A.e j) {z : ℝ} (hz : 2/3 < z) :
    Ray e u (i (v false)) (A.p j) z := by
  by_cases up : z < 1
  swap
  · exact (raw _ _).raise (le_of_not_gt up)
  let a := (2:ℝ)/3
  have pos (l : Bool) : 0 < lengths a l := by cases l <;> norm_num [lengths,a]
  have list := weighted_letters free v (lengths a) pos
  obtain ⟨x,hx,hx'⟩ := exists_between (show 1/3 < a+z-1 by unfold a; linarith)
  have f (l : Bool) : Ray e u (i (v l)) (A.x j) (x/lengths a l) := by
    refine whole _ _ ((lt_div_iff₀ (pos l)).mpr ?_)
    cases l <;> rw [lengths] <;> unfold a at * <;> linarith
  have p (l : Bool) : Ray e u (i (v l)) (A.p j) (1/lengths a l) := by
    refine (raw _ l).raise ((le_div_iff₀ (pos l)).mpr ?_)
    cases l <;> norm_num [lengths,a]
  have E := read A j H v sys hν (by norm_num [a] : a ≤ 1) (by linarith) up
    (by unfold a; linarith) (by linarith : x+1 < a+z) list raw f p zero
    (raw _ true) (by unfold a; linarith)
  rw [mark,A.slot_e] at E
  exact (Submodule.neg_mem_iff (raySpace sys (i (v false)) z)).mp E

theorem regular_power (mark : m true = A.s j) {s : ℝ} (hs : 0 ≤ s)
    (pas : ∀ r : ℝ, s < r → Ray e u (i (v true)) (A.x j) r)
    (meas : ∀ l, ∀ r : ℝ, 2/3 < r → Ray e u (i (v l)) (A.p j) r)
    {z : ℝ} (hz : s/(1+s) < z) : Ray e u (i (v false)) (A.x j) z := by
  by_cases up : z < 1
  swap
  · exact (raw _ _).raise (le_of_not_gt up)
  let a := 1/(1+s)
  have ha : 0 < a := by unfold a; positivity
  have u₀ : a ≤ 1 := (div_le_one (by linarith : 0 < 1+s)).mpr (by linarith)
  have h₀ : a*s < z := by rw [show a*s = s/(1+s) by unfold a; ring]; exact hz
  have h₁ : 1 < a+z := by
    rw [show a = 1-s/(1+s) by unfold a; field_simp; ring]
    linarith
  have pos (l : Bool) : 0 < lengths a l := by cases l; exact zero_lt_one; exact ha
  have small (l : Bool) : lengths a l ≤ 1 := by cases l; exact le_rfl; exact u₀
  have list := weighted_letters free v (lengths a) pos
  obtain ⟨x,hx,hx'⟩ := exists_between (show 1/3 < a+z-2/3 by linarith)
  obtain ⟨p,hp,hp'⟩ := exists_between (show 2/3 < a+z-x by linarith)
  have f (l : Bool) := whole l (x/lengths a l)
    (hx.trans_le (le_div_self (by linarith) (pos l) (small l)))
  have g (l : Bool) := meas l (p/lengths a l)
    (hp.trans_le (le_div_self (by linarith) (pos l) (small l)))
  obtain ⟨r,hr,hr'⟩ := exists_between ((lt_div_iff₀' ha).mpr h₀)
  have r₀ : Ray e u (i (v true)) (slot T (A.e j) (m true)) r := by
    rw [mark,A.slot_s]
    exact pas r hr
  have E := read A j H v sys hν u₀ (by linarith) up h₁.le
    (by linarith : x+p < a+z) list raw f g zero r₀ ((lt_div_iff₀' ha).mp hr')
  rw [mark,A.slot_s] at E
  exact E

end Exterior

end QINilpotent.PaperI
