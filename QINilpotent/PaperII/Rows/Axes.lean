module

public import QINilpotent.PaperII.Rows.Coordinates

/-! Omit the first column of an independent coordinate frame.
The corresponding field is exactly its first vector. Varying the
frame tests all coordinate directions. -/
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

omit [MeasurableSpace E] [BorelSpace E] in
theorem axis {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (σ : Fin (d+1) ↪ ι) (x : E) :
    cof (fun j : Fin d => dual b (σ j.succ)) (b ∘ σ) x = b (σ 0) := by
  classical
  let G (j : Fin d) : E → ℝ := dual b (σ j.succ)
  let A (i : Fin (d+1)) := rowMatrix G (i.removeNth (b ∘ σ)) x
  have e (i : Fin (d+1)) (j k : Fin d) :
      A i j k = if j.succ = i.succAbove k then 1 else 0 := by
    change fderiv ℝ (dual b (σ j.succ)) x (b (σ (i.succAbove k))) = _
    rw [(dual b _).hasFDerivAt.fderiv]
    simp [dual,Finsupp.single_apply]
  have z : A 0 = 1 := by
    ext j k
    simp [e,Matrix.one_apply]
  have n (i : Fin (d+1)) (hi : i ≠ 0) : (A i).det = 0 := by
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hi.symm
    apply Matrix.det_eq_zero_of_column_eq_zero k
    intro j
    rw [e,hk,ite_eq_right (Fin.succ_ne_zero _)]
  change ∑ i, (sign i * (A i).det) • b (σ i) = _
  rw [Finset.sum_eq_single 0]
  · simp [sign,z]
  · intro j _ hj
    rw [n j hj,mul_zero,zero_smul]
  simp

omit [BorelSpace E] [IsAddHaarMeasure μ] in
theorem all_axes (a : E → ℝ) (hd : d < finrank ℝ E)
    (h : ∀ L : Fin d → E →L[ℝ] ℝ, Equation μ a (fun i => L i))
    (j : Fin (finrank ℝ E)) :
    DivFree μ a (fun _ => finBasis ℝ E j) := by
  let e := Fin.castLEEmb hd
  let σ := e.trans (Equiv.swap (e 0) j).toEmbedding
  have t := h (fun i => dual (finBasis ℝ E) (σ i.succ)) (finBasis ℝ E ∘ σ)
  have f : cof (fun i : Fin d => dual (finBasis ℝ E) (σ i.succ)) (finBasis ℝ E ∘ σ) =
      fun _ => finBasis ℝ E j := by
    funext x
    rw [axis]
    simp [σ]
  rwa [f] at t

end QINilpotent.PaperII.Leaf
