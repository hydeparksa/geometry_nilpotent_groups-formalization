module

public import QINilpotent.PaperI.EstimateTests.Algebra
public import QINilpotent.PaperI.EstimateTests.Cancellation

/-! Transposition for weak pairings. Each fixed left derivative preserves
the estimate. A long enough string of derivatives permits arbitrary tests. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : (ℕ → Ω → ℝ) → Prop} {u v : Family e μ}

/-- Precomposition of a family of pairings by a test operator. -/
noncomputable def act (μ : Measure Ω) :
    End ℝ (Kernel e) →ₗ[ℝ] End ℝ (Family e μ) where
  toFun T := {
    toFun f n := (f n).comp T
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_add' S T := by
    refine LinearMap.ext fun f => funext fun n => LinearMap.ext fun φ => ?_
    exact (f n).map_add (S φ) (T φ)
  map_smul' r T := by
    refine LinearMap.ext fun f => funext fun n => LinearMap.ext fun φ => ?_
    exact (f n).map_smul r (T φ)

theorem act_apply (T : End ℝ (Kernel e)) (n : ℕ) (φ : Kernel e) :
    act μ T u n φ = u n (T φ) := rfl

theorem act_mul (S T : End ℝ (Kernel e)) :
    act μ (S*T) = act μ T * act μ S := rfl

theorem act_one (e : ExpChart G L) (μ : Measure Ω) :
    act μ (1 : End ℝ (Kernel e)) = 1 := rfl

theorem act_pow (T : End ℝ (Kernel e)) (m : ℕ) :
    act μ (T^m) = act μ T ^ m := by
  induction m with
  | zero => rw [pow_zero,pow_zero,act_one]
  | succ m ih => rw [pow_succ,act_mul,ih,pow_succ']

variable [IsTopologicalGroup G] (law : smoothLaw e)

/-- Unit derivative as a weak left derivative. -/
noncomputable def D {μ : Measure Ω} (law : smoothLaw e) :
    L →ₗ[ℝ] End ℝ (Family e μ) where
  toFun x := act μ (-(testField law univ x))
  map_add' x y := by
    rw [map_add,← map_add (act (e := e) μ)]
    exact congrArg (act μ) (neg_add (testField law univ x) (testField law univ y))
  map_smul' r x := by
    rw [map_smul,RingHom.id_apply,← map_smul (act (e := e) μ)]
    exact congrArg (act μ) (smul_neg r (testField law univ x)).symm

theorem D_apply (x : L) (n : ℕ) (φ : Kernel e) :
    D law x u n φ = -u n (testField law univ x φ) :=
  map_neg (u n) _

theorem D_test (x : L) : D (μ := μ) law x = act μ (-(testField law univ x)) := rfl

variable [MeasurableSpace L] {ν : Measure L} {m m' : ℕ} (C : Costs P)
include C

theorem Tested.derivative (h : Tested P ν 0 u) (x : L) : Tested P ν 0 (D law x u) := by
  refine h.transport C fun K hK => ⟨K,hK,fun b => ?_⟩
  obtain ⟨A,hA,t⟩ := field_size law hK b x
  refine ⟨b+1,A,hA,fun φ hs _ ha =>
    ⟨_,(hs.field law x).neg,.trivial _ _,?_,fun _ => rfl⟩⟩
  simpa only [mul_one] using (t hs ha).neg

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} (H : Stratified e δ i c)
    [FiniteDimensional ℝ L] [BorelSpace L] [IsAddHaarMeasure ν]

theorem Tested.field (h : Tested P ν m u) (x : L) :
    Tested P ν (c*(m-1)) (D (stratifiedLaw H) x u) := by
  refine h.transport C fun K hK => ⟨K,hK,fun b => ?_⟩
  obtain ⟨A,hA,t⟩ := field_size (stratifiedLaw H) hK b x
  refine ⟨b+1,A,hA,fun φ hs hc ha =>
    ⟨_,(hs.field (stratifiedLaw H) x).neg,?_,?_,fun _ => rfl⟩⟩
  · exact (((hc.words H).anyField H x).neg).ordinary H le_rfl
  · simpa only [mul_one] using (t hs ha).neg

theorem High.derivative (h : High P ν u) (x : L) :
    High P ν (D (stratifiedLaw H) x u) := by
  obtain ⟨_,h⟩ := h
  exact (h.field C H x).high

include H in
theorem High.times {p : L → ℝ} (hp : ContDiff ℝ ∞ p) {a b : ℕ}
    (sc : Scales e δ a b p) (h : High P ν u) :
    High P ν (act μ (timesTest hp) u) := by
  obtain ⟨m,h⟩ := h
  refine ⟨c*(m-1)+1+a,h.transport C fun K hK => ⟨K,hK,fun d => ?_⟩⟩
  obtain ⟨A,hA,t⟩ := times_size (e := e) hp hK d
  refine ⟨d,A,hA,fun φ hs hc ha =>
    ⟨_,hs.times hp,hc.times H hp sc (by omega),?_,fun _ => rfl⟩⟩
  simpa only [mul_one] using t hs ha

omit C [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L] in
theorem test_power {K : Set L} (hK : IsCompact K) (b k : ℕ) (x : L) :
    ∃ A : ℝ, 0 < A ∧ ∀ {φ : Kernel e}, Supported K φ → SmallTest (b+k) 1 φ →
      Supported K (((-testField law univ x)^k) φ) ∧ SmallTest b A (((-testField law univ x)^k) φ) := by
  induction k generalizing b with
  | zero =>
    refine ⟨1,one_pos,fun {_} hs ha => ?_⟩
    simpa using And.intro hs ha
  | succ k ih =>
    obtain ⟨A,hA,t⟩ := field_size law hK b x
    obtain ⟨B,hB,g⟩ := ih (b+1)
    refine ⟨A*B,mul_pos hA hB,fun {_} hs ha => ?_⟩
    obtain ⟨hs',ha'⟩ := g hs (ha.mono (by omega) le_rfl)
    rw [pow_succ',mul_apply_eq_comp,LinearMap.neg_apply]
    exact ⟨(hs'.field law x).neg,(t hs' ha').neg⟩

omit C [MeasurableSpace L] [BorelSpace L] in
theorem power_cancel (φ : Kernel e) (x : L) (k : ℕ) :
    WordCancel (stratifiedLaw H) i k (((-testField (stratifiedLaw H) univ x)^k) φ) := by
  induction k with
  | zero => exact WordCancel.trivial _ _ _
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,LinearMap.neg_apply]
    exact (ih.anyField H x).neg

theorem Tested.power (h : Tested P ν m u) (x : L) {k : ℕ} (hk : c*(m-1)+1 ≤ k) :
    Tested P ν 0 ((D (stratifiedLaw H) x ^ k) u) := by
  rw [D_test,← act_pow]
  refine h.transport C fun K hK => ⟨K,hK,fun b => ?_⟩
  obtain ⟨A,hA,t⟩ := test_power (stratifiedLaw H) hK b k x
  refine ⟨b+k,A,hA,fun φ hs _ ha => ?_⟩
  obtain ⟨hs',ha'⟩ := t hs ha
  exact ⟨_,hs',(power_cancel H φ x k).ordinary H hk,ha',fun _ => rfl⟩

theorem High.eventually_power (h : High P ν u) :
    ∃ k₀, ∀ k ≥ k₀, ∀ x : L, Tested P ν 0 ((D (stratifiedLaw H) x ^ k) u) := by
  obtain ⟨m,h⟩ := h
  exact ⟨_,fun _ hk x => h.power C H x hk⟩

end QINilpotent.PaperI.Estimates
