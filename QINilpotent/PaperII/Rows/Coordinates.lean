module

public import QINilpotent.PaperII.Rows.Expand

/-! The analytic property needed of the horizontal projection.
Each source coordinate is a pointwise limit of equi-Lipschitz
functions whose differentials are locally Lipschitz combinations
of the horizontal differentials. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ] {s : Set E}
    {a b χ : E → ℝ} {Y Z : E → E} {k l : ℝ≥0} {x : E}
    {d : ℕ} {v : Fin (d+1) → E} {w : Fin d → E} {j : Fin d}
    {g : Fin d → E → ℝ} {ξ : E →L[ℝ] ℝ}
open Forms
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {u : E → V} {η : V →L[ℝ] ℝ}

def ApproximatesCoordinates (μ : Measure E) (u : E → V) : Prop :=
  ∀ ξ : E →L[ℝ] ℝ, ∃ (k : ℝ≥0) (q : ℕ → E → ℝ),
    LipschitzWith k ξ ∧ (∀ n, LipschitzWith k (q n)) ∧
    (∀ x, Tendsto (fun n => q n x) atTop (𝓝 (ξ x))) ∧
    ∀ n, ∃ C : E → V →L[ℝ] ℝ, LocallyLipschitz C ∧
      ∀ᵐ x ∂μ, ∀ w, fderiv ℝ (q n) x w = C x (fderiv ℝ u x w)

theorem initial_rows (hu : LipschitzWith l u)
    (h : ∀ α : Form V d, weakClosed μ (fun x => a x •
      α.compContinuousLinearMap (fderiv ℝ u x))) (P : Fin d → V →L[ℝ] ℝ) :
    Equation μ a (fun i => P i ∘ u) := by
  apply equation_of_weak (h ((top d).compContinuousLinearMap (ContinuousLinearMap.pi P)))
  filter_upwards [hu.ae_differentiableAt] with x hx
  have t : rows (fun i => P i ∘ u) x = (ContinuousLinearMap.pi P).comp (fderiv ℝ u x) := by
    ext y i
    change fderiv ℝ (P i ∘ u) x y = _
    rw [((P i).hasFDerivAt.comp x hx.hasFDerivAt).fderiv]
    rfl
  rw [t]
  rfl

theorem ApproximatesCoordinates.replace (h : ApproximatesCoordinates μ u)
    (hu : LipschitzWith l u) (ha : Bounded a) (hg : LipRows g) (j : Fin d)
    (t : ∀ η : V →L[ℝ] ℝ, Equation μ a (Function.update g j (η ∘ u)))
    (ξ : E →L[ℝ] ℝ) : Equation μ a (Function.update g j ξ) := by
  obtain ⟨k,q,hp,hq,lim,m⟩ := h ξ
  apply limit_row hg ha hq hp lim
  intro n
  obtain ⟨C,hC,e⟩ := m n
  let b := finBasis ℝ V
  let c (i) (x) := C x (b i)
  have hc (i) : LocallyLipschitz (c i) :=
    (ContinuousLinearMap.apply ℝ ℝ (b i)).lipschitzWith.locallyLipschitz.comp hC
  refine replace_row hg ha (hq n) (q := fun i => dual b i ∘ u)
    (fun i => ⟨_,(dual b i).lipschitzWith.comp hu⟩) hc ?_ (fun i => t (dual b i))
  filter_upwards [e,hu.ae_differentiableAt] with x hx dx
  intro y
  rw [hx]
  conv_lhs => rw [← b.sum_repr (fderiv ℝ u x y),map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,((dual b i).hasFDerivAt.comp x dx.hasFDerivAt).fderiv,smul_eq_mul,mul_comm]
  rfl

theorem source_rows (h : ApproximatesCoordinates μ u)
    (hu : LipschitzWith l u) (ha : Bounded a)
    (t : ∀ α : Form V d, weakClosed μ (fun x => a x •
      α.compContinuousLinearMap (fderiv ℝ u x))) (L : Fin d → E →L[ℝ] ℝ) :
    Equation μ a (fun i => L i) := by
  let G (s : Finset (Fin d)) (P : Fin d → V →L[ℝ] ℝ) (i : Fin d) : E → ℝ :=
    if i ∈ s then L i else P i ∘ u
  have law (s : Finset (Fin d)) (P : Fin d → V →L[ℝ] ℝ) : Equation μ a (G s P) := by
    induction s using Finset.induction_on generalizing P with
    | empty => simpa [G] using initial_rows hu t P
    | @insert j s hj ih =>
      have lg : LipRows (G s P) := by
        intro i
        by_cases f : i ∈ s
        · simp only [G,ite_eq_left f]
          exact ⟨_,(L i).lipschitzWith⟩
        simp only [G,ite_eq_right f]
        exact ⟨_,(P i).lipschitzWith.comp hu⟩
      have e : G (insert j s) P = Function.update (G s P) j (L j) := by
        funext i
        by_cases n : i = j <;> simp [G,n]
      rw [e]
      refine h.replace hu ha lg j (fun η => ?_) _
      have f : Function.update (G s P) j (η ∘ u) = G s (Function.update P j η) := by
        funext i
        by_cases n : i = j <;> simp [G,n,hj]
      rw [f]
      exact ih _
  simpa [G] using law Finset.univ 0

end QINilpotent.PaperII.Leaf
