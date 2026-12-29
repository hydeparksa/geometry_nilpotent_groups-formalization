module

public import QINilpotent.PaperI.EstimateGrading.Positive

/-! Formal degrees for arbitrary positive integral letter weights. The
decomposition of a row is just the partition of its finite support. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module PaperII


open PaperII.FiniteType

variable {ι κ α : Type*} {a : ι → ℕ} {b : κ → ℕ}

def degree (a : ι → ℕ) (w : List ι) := (w.map a).sum

theorem degree_nil (a : ι → ℕ) : degree a [] = 0 := rfl

theorem degree_cons (a : ι → ℕ) (x : ι) (w : List ι) :
    degree a (x::w) = a x + degree a w := rfl

theorem degree_append (a : ι → ℕ) (w v : List ι) :
    degree a (w++v) = degree a w + degree a v := by
  simp [degree]

theorem degree_replicate (a : ι → ℕ) (k : ℕ) (j : ι) :
    degree a (List.replicate k j) = k * a j := by
  simp [degree,List.sum_replicate]

noncomputable def selectDegree (d : α → ℕ) (n : ℕ) : End ℂ (α →₀ ℂ) where
  toFun := Finsupp.filter fun x => n = d x
  map_add' x y := by
    ext a
    simp only [Finsupp.filter_apply,add_apply]
    split <;> simp
  map_smul' c x := by
    ext a
    simp only [Finsupp.filter_apply,smul_apply,RingHom.id_apply]
    split <;> simp

theorem select_apply (d : α → ℕ) (n : ℕ) (r : α →₀ ℂ) (x : α) :
    selectDegree d n r x = if n = d x then r x else 0 := Finsupp.filter_apply _ _ _

noncomputable def onSupport (d : α → ℕ) : Weights (α →₀ ℂ) where
  part := selectDegree d
  decompose r := by
    classical
    obtain ⟨k,hk⟩ := (r.support.image d).exists_nat_subset_range
    have le (x : α) (h : r x ≠ 0) : d x < k :=
      Finset.mem_range.mp (hk (Finset.mem_image_of_mem d (Finsupp.mem_support_iff.mpr h)))
    refine ⟨k,fun n hn => ?_,?_⟩
    · ext x
      rw [select_apply,zero_apply]
      split
      · exact by_contra fun h => by have := le x h; omega
      · rfl
    · ext x
      simp only [sum_apply,select_apply,Finset.sum_ite_eq',Finset.mem_range]
      split
      · rfl
      · exact (by_contra fun h => by have := le x h; omega : r x = 0).symm

theorem pure_single (d : α → ℕ) (x : α) (z : ℂ) :
    (onSupport d).pure (d x) (Finsupp.single x z) := by
  classical
  intro n
  ext y
  change selectDegree d n _ y = _
  rw [select_apply]
  by_cases h : y = x
  · subst y
    split <;> simp
  · split_ifs <;> simp [h]

noncomputable def grading (a : ι → ℕ) (b : κ → ℕ) : Weights (Row ι κ) :=
  onSupport (fun t => degree a t.1 + b t.2)

theorem term_pure (a : ι → ℕ) (b : κ → ℕ) (w : List ι) (j : κ) :
    (grading a b).pure (degree a w + b j) (term w j) :=
  pure_single _ _ _

theorem prepend_degree (a : ι → ℕ) (b : κ → ℕ) (i : ι) :
    (grading a b).raises (a i) (prepend i) := by
  intro n r
  induction r using row_induction with
  | zero => simp
  | add x y hx hy =>
    rw [map_add,map_add,map_add,hx,hy]
    split <;> simp
  | mul c w j =>
    rw [map_smul,map_smul,map_smul,prepend_term,term_pure a b (i::w) j n,
      term_pure a b w j (n - a i),degree_cons]
    split_ifs <;> first | omega | simp [prepend_term]

theorem word_degree {M : Type*} [AddCommGroup M] [Module ℂ M]
    {p : Weights M} {X : ι → End ℂ M} (h : ∀ i, p.raises (a i) (X i))
    (w : List ι) : p.raises (degree a w) (word X w) := by
  induction w with
  | nil => intro n x; simp [degree_nil,word_nil]
  | cons i w ih => exact (h i).mul ih

/-- All unknown degrees can be shifted by the same constant. -/
def Graded (a : ι → ℕ) (b : κ → ℕ) (S : Set (Row ι κ)) : Prop :=
  ∀ r ∈ S, ∃ d, (grading a b).pure d r

theorem graded_unit {S : Set (Row ι κ)} (hom : homogeneous b S) :
    Graded (fun _ => 1) b S := by
  intro r hr
  obtain ⟨d,h⟩ := hom r hr
  refine ⟨d,fun n => ?_⟩
  rw [← h]
  clear h hr
  induction r using row_induction with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | mul c w j =>
    rw [map_smul,map_smul,term_pure _ _ _ _ _,pure_term _ _ _ _]
    have eq : degree (fun _ => 1) w = w.length := by
      induction w with
      | nil => rfl
      | cons i w ih => rw [degree_cons,ih,List.length_cons,Nat.add_comm]
    rw [eq]

end QINilpotent.PaperI.Estimates
