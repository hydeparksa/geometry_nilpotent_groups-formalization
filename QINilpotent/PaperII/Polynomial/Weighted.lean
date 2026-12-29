module

public import QINilpotent.PaperII.Polynomial.LeftFrame

/-! Ordinary degree at most d gives Carnot degree at most cd,
where c bounds the step. Use finite sums of smooth homogeneous
components to keep track of the latter degree. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module MeasureTheory Measure Filter Topology Set Metric
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {p q : L → ℂ} {n a b : ℕ}

inductive Weighted (e : ExpChart G L) (D : Dilations G) (n : ℕ) : (L → ℂ) → Prop
  | zero : Weighted e D n (fun _ => 0)
  | piece {a : ℕ} {p : L → ℂ} : a ≤ n → ContDiff ℝ ∞ p → Scales e D a 0 p → Weighted e D n p
  | add {p q : L → ℂ} : Weighted e D n p → Weighted e D n q →
      Weighted e D n (fun x => p x + q x)

theorem Weighted.sum {ι : Type*} (s : Finset ι) {p : ι → L → ℂ}
    (h : ∀ i ∈ s, Weighted e D n (p i)) : Weighted e D n (fun x => ∑ i ∈ s, p i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact .add (h j (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem Weighted.mul {f : L → ℝ} (hf : ContDiff ℝ ∞ f) (s : Scales e D a 0 f)
    (h : Weighted e D b p) (le : a+b ≤ n) : Weighted e D n (fun x => f x • p x) := by
  induction h with
  | zero => simp only [smul_zero]; exact .zero
  | add _ _ h k => simp only [smul_add]; exact .add h k
  | @piece j p hj hp k =>
    refine .piece (a := a+j) (by omega) (hf.smul hp) ?_
    intro r hr x
    have d := s r hr x
    have t := k r hr x
    rw [pow_zero,one_smul] at d t
    dsimp only
    rw [pow_zero,one_smul,d,t,pow_add,smul_eq_mul,mul_smul,smul_comm (f x),mul_smul]

variable [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    (H : Stratified e D i c)

include H in
theorem Poly.weighted (h : Poly n p) : Weighted e D (c*(n-1)) p := by
  induction h with
  | zero => exact .zero
  | const =>
    exact .piece (Nat.zero_le _) contDiff_const (fun _ _ _ => rfl)
  | add _ _ h k => exact .add h k
  | @mul n l p hp h =>
    cases n with
    | zero =>
      rw [show p = fun _ => 0 from hp.at_zero]
      simp only [smul_zero]
      exact .zero
    | succ n =>
      have eq (x : L) : l x • p x = ∑ j ∈ Finset.range c, l (H.layer j x) • p x := by
        rw [← Finset.sum_smul,← _root_.map_sum,H.sum_layers]
      rw [funext eq]
      apply Weighted.sum
      intro j hj
      have sm : ContDiff ℝ ∞ (fun x => l (H.layer j x)) :=
        l.toContinuousLinearMap.contDiff.comp (H.layer j).toContinuousLinearMap.contDiff
      apply h.mul sm (a := j+1)
      · intro r hr x
        dsimp only
        rw [pow_zero,one_smul,H.layer_scale _ hr,map_smul]
      · simp only [Nat.succ_sub_one,Nat.mul_succ]
        have := Finset.mem_range.mp hj
        omega

open FiniteType

variable [MeasurableSpace L] [BorelSpace L] {ν : Measure L} [IsAddHaarMeasure ν]
    {Ω : Set G} {F : Functional e Ω}

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [BorelSpace L] [IsAddHaarMeasure ν] in
theorem Represents.unique {U : Functional e Ω} (h : Represents ν F p) (h' : Represents ν U p) :
    F = U :=
  LinearMap.ext fun φ => (h.2 φ).trans (h'.2 φ).symm

theorem Represents.killed_piece (h : Represents ν F p) (s : Scales e D a b p) (lt : a < b+n) :
    killed (horizontal (stratifiedLaw H) Ω i) n F := by
  induction n generalizing p b F with
  | zero =>
    rw [show p = fun _ => 0 from funext (s.zero h.1.continuous (by omega))] at h
    rw [h.unique Represents.zero]
    exact killed.zero _ _
  | succ n ih =>
    apply killed.of_step
    intro v
    exact ih (h.left H (mem_first_stratum _ _ v))
      (s.left (stratifiedLaw H) h.1 (j := 0) (fun _ hr => H.weight (mem_first_stratum _ _ v) hr))
      (by omega)

theorem Weighted.killed (h : Weighted e D n p) (ν : Measure L) [IsAddHaarMeasure ν] (Ω : Set G) :
    ∃ F, Represents ν F p ∧ killed (horizontal (stratifiedLaw H) Ω i) (n+1) F := by
  induction h with
  | zero => exact ⟨_,.zero,killed.zero _ _⟩
  | piece le hp s =>
    have h : Represents ν (density (e := e) (Ω := Ω) ν hp.continuous) _ := ⟨hp,fun _ => rfl⟩
    exact ⟨_,h,h.killed_piece H s (by omega)⟩
  | add _ _ h k =>
    obtain ⟨f,hf,a⟩ := h
    obtain ⟨g,hg,b⟩ := k
    exact ⟨_,hf.add hg,a.add b⟩

theorem Represents.killed_horizontal (h : Represents ν F p) (hp : Poly (n+1) p) :
    killed (horizontal (stratifiedLaw H) Ω i) (c*n+1) F := by
  obtain ⟨f,hf,k⟩ := (hp.weighted H).killed H ν Ω
  rw [h.unique hf]
  exact k

end QINilpotent.PaperII.Weak
