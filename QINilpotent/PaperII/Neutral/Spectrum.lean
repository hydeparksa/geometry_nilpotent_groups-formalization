module

public import QINilpotent.PaperII.Neutral.Subcomplex

/-! An insertion shifts logarithmic weights by the weight of the inserted vector. -/
@[expose] public section
namespace QINilpotent.PaperII.Neutral
open Module Forms Homology Cut Set
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {m n s : ℕ} {x y : L} {M N P : Submodule ℝ L}
    {C : Chain L n} {u : Fin n → L} {p : Fin s → L}
    {A : L →L[ℝ] L} {r t : ℝ} {w : Fin s → ℝ} {W : Submodule ℝ L}

noncomputable def action (A : L →L[ℝ] L) (n : ℕ) : Chain L n →L[ℝ] Chain L n :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E:=Chain L n) (F':=Chain L n) (pushChain A n)

noncomputable abbrev level (A : L →L[ℝ] L) (n : ℕ) := eig (L := Chain L n) (action A n)

noncomputable abbrev levels (A : L →L[ℝ] L) (n : ℕ) := band (L := Chain L n) (action A n)

theorem eigen : C ∈ level A n r ↔ pushChain A n C = Real.exp r • C :=
  mem_eig

theorem fixed_chain : C ∈ level A n 0 ↔ pushChain A n C = C :=
  fixed

theorem low_mono (h : r ≤ t) (A : L →L[ℝ] L) (n : ℕ) :
    levels A n (Iio r) ≤ levels A n (Iio t) :=
  band_le fun _ h' => in_band (lt_of_lt_of_le h' h)

theorem low_disjoint (A : L →L[ℝ] L) (n : ℕ) (h : r ≤ t) :
    Disjoint (levels A n (Iio r)) (level A n t) :=
  (band_disjoint _ (Iio_disjoint_Ici h)).mono_right (in_band le_rfl)

theorem weight_insert (hx : x ∈ eig A r) (hc : C ∈ level A n t) :
    insertAt n x C ∈ level A (n+1) (r+t) := by
  rw [eigen,push_insert,mem_eig.mp hx,eigen.mp hc,insert_scale,map_smul,smul_smul,Real.exp_add]

theorem low_insert (hx : x ∈ eig A r) (hc : C ∈ levels A n (Iio t)) :
    insertAt n x C ∈ levels A (n+1) (Iio (r+t)) := by
  refine band_induction (motive := fun D => insertAt n x D ∈ levels A (n+1) (Iio (r+t)))
    hc (fun v hv _ h => in_band (add_lt_add_right hv _) (weight_insert hx h)) ?_ ?_
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro B D hb hd
    rw [map_add]
    exact Submodule.add_mem _ hb hd

theorem weight_pile (hp : ∀ j, p j ∈ eig A (w j)) (hc : C ∈ level A n t) :
    pile n p C ∈ level A (n+s) ((∑ j, w j) + t) := by
  induction s with
  | zero => rw [Finset.sum_of_isEmpty,zero_add]; exact hc
  | succ s ih =>
    rw [Fin.sum_univ_succ,add_assoc]
    exact weight_insert (hp 0) (ih (w := Fin.tail w) (p := Fin.tail p) fun j => hp j.succ)

theorem part_neutral (hN : N ≤ eig A 0) : part N n ≤ level A n 0 := by
  apply part_le
  intro u hu
  rw [fixed_chain,Euler.push_simple]
  exact congrArg simple (funext fun j => fixed.mp (hN (hu j)))

theorem empty_fixed (A : L →L[ℝ] L) : ⊤ ≤ level A 0 0 := by
  rw [← part_zero (eig A 0)]
  exact part_neutral le_rfl

end QINilpotent.PaperII.Neutral
