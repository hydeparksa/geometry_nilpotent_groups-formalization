module

public import QINilpotent.PaperI.EstimatePerturb.High
public import QINilpotent.PaperI.AreaWeak.Boxes

/-! A common starting height and a common positive weight gap.
Repeated descent is a finite induction, with no smallness assumption on
the coefficients of the error terms. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Perturb
open Areas Scaling
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α β γ : Type*}
    [MeasurableSpace L] {ν : Measure L} {P : (ℕ → Ω → ℝ) → Prop}
    {u : Family e μ} {h k : ℝ} {m : ℕ}

noncomputable abbrev A (h : ℝ) (f : α → Family e μ) : α → Family e μ :=
  fun i => atHeight h (f i)

abbrev Good (ν : Measure L) (f : α → Family e μ) : Prop :=
  ∀ i, High (Square μ) ν (f i)

theorem gap [Finite β] {s : β → Finset γ} {δ : β → γ → ℝ}
    (pos : ∀ i j, j ∈ s i → 0 < δ i j) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i j, j ∈ s i → ε ≤ δ i j := by
  classical
  let := Fintype.ofFinite β
  let U := Finset.univ.sigma s
  have mem (i : β) (j : γ) (hj : j ∈ s i) : ⟨i,j⟩ ∈ U :=
    Finset.mem_sigma.mpr ⟨Finset.mem_univ _,hj⟩
  by_cases hu : U.Nonempty
  · obtain ⟨x,hx,hmin⟩ := U.exists_min_image (fun x => δ x.1 x.2) hu
    exact ⟨_,pos _ _ (Finset.mem_sigma.mp hx).2,fun i j hj => hmin _ (mem i j hj)⟩
  exact ⟨1,one_pos,fun _ _ hj => (hu ⟨_,mem _ _ hj⟩).elim⟩

theorem descend {Q : ℝ → Prop} {ε : ℝ} (he : 0 < ε)
    (raise : ∀ {h k}, h ≤ k → Q h → Q k)
    (step : ∀ h, 0 ≤ h → Q (h+ε) → Q h) (start : ∃ h, Q h) : Q 0 := by
  have lower (n : ℕ) : Q (n * ε) → Q 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact fun q => ih (step _ (by positivity) q)
  obtain ⟨h,hh⟩ := start
  obtain ⟨n,hn⟩ := exists_nat_gt (h/ε)
  exact lower n (raise ((div_lt_iff₀ he).mp hn).le hh)

variable {f : α → Family e μ}

theorem common [Finite α] (h : ∀ i, ∃ d, High (Square μ) ν (atHeight d (f i))) :
    ∃ d, Good ν (A d f) := by
  choose d hd using h
  obtain ⟨a,ha⟩ := (finite_range d).bddAbove
  exact ⟨a,fun i => (hd i).higher (ha (mem_range_self i))⟩

variable [IsProbabilityMeasure μ]

theorem initial {r k : ℝ} (h : High (BoundedSeq μ) ν (atHeight r u)) (lt : r < k) :
    High (Square μ) ν (atHeight k u) := by
  have hh := h.of_bounded (sub_pos.mpr lt)
  rwa [atHeight_comp,sub_add_cancel] at hh

theorem initial_bounded [Finite α] (h : ∀ i, ∃ d, High (BoundedSeq μ) ν (atHeight d (f i))) :
    ∃ d, Good ν (A d f) := by
  apply common
  intro i
  obtain ⟨d,hd⟩ := h i
  exact ⟨d+1,initial hd (by linarith)⟩

theorem initial_weak {r d : ℝ} (ν : Measure L) (h : WeakCost d u) :
    ∃ k, High (Square μ) ν (atHeight k (atHeight r u)) := by
  refine ⟨d-r+1,?_⟩
  rw [atHeight_comp]
  exact (h.strict ν (by linarith)).high

theorem initial_box [MeasurableSpace G] [BorelSpace G] (ρ : Measure G)
    [IsFiniteMeasureOnCompacts ρ] (ν : Measure L) (e : ExpChart G L)
    {r d : ℝ} {g : ℕ → G → Mark.Hilbert μ} (hg : ∀ n, Continuous (g n)) (h : BoxCost d g) :
    ∃ k, High (Square μ) ν (atHeight k (atHeight r (paired (e := e) ρ g hg))) :=
  initial_weak ν (h.weak ρ hg)

end Perturb

end QINilpotent.PaperI.Estimates
