module

public import QINilpotent.PaperII.Homology.Class

/-! The principal minor expansion of the determinant. First choose
the rows coming from the endomorphism. The identity rows outside this
set contribute a unit block. -/
@[expose] public section
namespace QINilpotent.PaperII.Euler
open Module Filter Topology Set Metric Forms Homology
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

open Matrix

noncomputable def principalMinor (A : Matrix ι ι ℝ) (s : Finset ι) :=
  det (A.toBlock (· ∈ s) (· ∈ s))

noncomputable def rows (A : Matrix ι ι ℝ) (s : Finset ι) : Matrix ι ι ℝ :=
  Matrix.of (s.piecewise (fun i j => -(A i j)) (fun i j => (1 : Matrix ι ι ℝ) i j))

omit [Fintype ι] in
theorem rows_mem (A : Matrix ι ι ℝ) (s : Finset ι) {i : ι} (h : i ∈ s) (j : ι) :
    rows A s i j = -A i j := by simp [rows,h]

omit [Fintype ι] in
theorem rows_out (A : Matrix ι ι ℝ) (s : Finset ι) {i : ι} (h : i ∉ s) (j : ι) :
    rows A s i j = (1 : Matrix ι ι ℝ) i j := by simp [rows,h]

theorem rows_det (A : Matrix ι ι ℝ) (s : Finset ι) :
    det (rows A s) = (-1)^s.card * principalMinor A s := by
  have b : (rows A s).toBlock (· ∈ s) (· ∈ s) = -A.toBlock (· ∈ s) (· ∈ s) :=
    Matrix.ext fun i j => rows_mem _ _ i.property j.val
  have c : (rows A s).toBlock (· ∉ s) (· ∉ s) = 1 := by
    ext i j
    rw [Matrix.toBlock_apply,rows_out _ _ i.property,Matrix.one_apply,Matrix.one_apply]
    simp only [Subtype.val_inj]
  have z (i : ι) (h : i ∉ s) (j : ι) (k : j ∈ s) : rows A s i j = 0 := by
    rw [rows_out _ _ h,Matrix.one_apply,ite_eq_right (by rintro rfl; exact h k)]
  have e : Subtype.fintype (fun x => x ∈ s) = Finset.Subtype.fintype s := Subsingleton.elim _ _
  rw [Matrix.twoBlockTriangular_det _ (· ∈ s) z,b,c,det_one,mul_one,e,det_neg,
    Fintype.card_coe]
  rfl

theorem det_principal (A : Matrix ι ι ℝ) :
    det (1-A) = ∑ s : Finset ι, (-1)^s.card * principalMinor A s := by
  have eq : det (-A + 1) = ∑ s : Finset ι, det (rows A s) :=
    (Matrix.detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ).toMultilinearMap.map_add_univ
      (fun i j => -(A i j)) (fun i j => (1 : Matrix ι ι ℝ) i j)
  rw [sub_eq_neg_add,eq]
  exact Finset.sum_congr rfl fun s _ => rows_det A s

theorem det_by_size (A : Matrix ι ι ℝ) :
    det (1-A) = ∑ n ∈ Finset.range (Fintype.card ι + 1),
      (-1)^n * ∑ s : Set.powersetCard ι n, principalMinor A s.val := by
  rw [det_principal]
  have b : ∀ s ∈ (Finset.univ : Finset (Finset ι)),
      s.card ∈ Finset.range (Fintype.card ι + 1) :=
    fun s _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ s))
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) b]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]
  let S := Finset.univ.filter (fun s : Finset ι => s.card = n)
  have e : ∀ s, s ∈ S ↔ s ∈ Set.powersetCard ι n := fun s => by
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]; rfl
  rw [Finset.sum_subtype S e]
  exact Finset.sum_congr rfl fun s _ => by rw [Set.powersetCard.card_eq]

end QINilpotent.PaperII.Euler
