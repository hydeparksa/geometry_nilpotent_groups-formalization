module

public import QINilpotent.PaperI.PowerSymbol.Injective

/-! The fixed leading system of weak equations controls all its unknowns by the character criterion of §3. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open PaperII.Weak Estimates PaperII.FiniteType

variable {U Z ι κ τ : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    {t : Triple U Z} (f : Flag.Frame t κ)
variable {x : ι → U} {w : ι → ℚ}
variable (b : Basis τ ℝ Z) [Fintype κ]
open ComplexPair
variable {G L V Ω : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    (H : Stratified e δ i c) (v : Basis ι ℝ V) {μ : Measure Ω}

noncomputable def combination {M : Type*} [AddCommGroup M] [Module ℝ M]
    (l : Dual ℝ U) (u : κ ⊕ τ → M) : M :=
  ∑ k, l (f.e k) • u (.inl k)

theorem evaluate_linear (l : Dual ℝ U) (u : κ ⊕ τ → Family e μ) :
    evaluate (operators μ H v) (fun k => ofReal (u k)) (linearRow f l) =
      ofReal (combination f l u) := by
  simp only [linearRow,map_sum,map_smul,evaluate_term,word_nil,one_apply_eq_self,combination]
  refine Finset.sum_congr rfl fun k _ => ?_
  apply ComplexPair.ext
  intro z
  rw [part_smul,part_real,ofReal_part,ofReal_part,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,mul_comm,smul_smul]

noncomputable def principalSystem (x : ι → U) (u : κ ⊕ τ → Family e μ) :
    Test w f.w τ → Family e μ
  | .second j k r => D (stratifiedLaw H) (i (v k)) (D (stratifiedLaw H) (i (v j)) (u (.inr r))) +
      combination f (slot f.leading x (b.coord r) j k) u
  | .kernel k => combination f ((f.e.coord k).comp (dismissed f)) u
  | .first j k _ _ => D (stratifiedLaw H) (i (v j)) (u (.inl k))

theorem evaluate_principal (u : κ ⊕ τ → Family e μ) (a : Test w f.w τ) :
    evaluate (operators μ H v) (fun k => ofReal (u k)) (leadingRow f b x a) =
      ofReal (principalSystem f b H v x u a) := by
  cases a <;> simp only [leadingRow,principalSystem,map_add,evaluate_linear,evaluate_term,
    word_cons,word_nil,mul_apply_eq_comp,one_apply_eq_self,operators,extend_real]

variable [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    {ν : Measure L} [Measure.IsAddHaarMeasure ν] [Finite ι] [Finite τ]
    {f b H v} {u : κ ⊕ τ → Family e μ}

theorem Marks.solve (h : Marks f x w) (a : ∀ r : Test w f.w τ,
    High (Square μ) ν (principalSystem f b H v x u r)) :
    ∀ k, High (Square μ) ν (u k) := by
  apply character_real H (squareCosts μ) v (fun _ => one_pos) (graded_rows f b) (h.injective b)
  rintro _ ⟨r,rfl⟩
  rw [evaluate_principal]
  exact (real_high_iff (squareCosts μ)).mpr (a r)

end QINilpotent.PaperI.Powers
