module

public import QINilpotent.PaperII.Bigrading.Action

/-! Collect homogeneous bases. The sigma type of the indices is finite
because these vectors form a basis, with no bound on the step needed
for the count. -/
@[expose] public section
namespace QINilpotent.PaperII.Bigrading
open Module Set Parity
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} (law : ContDiff ℝ ∞ e.product) {x y : L} {z : L}
    {a b : ℤ} {p q : Parity.Degree} {m n : ℕ}
    [FiniteDimensional ℝ L] {P : Multiset Parity.Degree}

abbrev degrees {ι : Type*} [Fintype ι] (w : ι → Parity.Degree) : Multiset Parity.Degree :=
  Finset.univ.val.map w

structure Grading {ι : Type*} [Fintype ι] (e : ExpChart G L) (x y : L)
    (b : Basis ι ℝ L) (w : ι → Parity.Degree) : Prop where
  mem : ∀ j, b j ∈ part e x y (w j)
  profile : Profile e x y (degrees w)

abbrev Index (e : ExpChart G L) (x y : L) :=
  Σ p : Parity.Degree, Fin (finrank ℝ (part e x y p))

private def fibre (p : Parity.Degree) :
    {j : Index e x y // p = j.1} ≃ Fin (finrank ℝ (part e x y p)) where
  toFun := by
    rintro ⟨⟨q,j⟩,h⟩
    change p = q at h
    subst q
    exact j
  invFun j := ⟨⟨p,j⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨q,j⟩,h⟩
    change p = q at h
    subst q
    rfl
  right_inv _ := rfl

theorem grading (d : DirectSum.IsInternal (part e x y)) :
    ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι ℝ L) (w : ι → Parity.Degree),
      Grading e x y b w := by
  let b : Basis (Index e x y) ℝ L := d.collectedBasis (fun _ => Module.finBasis ℝ _)
  let := Module.Finite.finite_basis b
  let := Fintype.ofFinite (Index e x y)
  refine ⟨_,inferInstance,b,Sigma.fst, fun j =>
    d.collectedBasis_mem (fun _ => Module.finBasis ℝ _) j, ⟨?_⟩⟩
  intro a b
  rw [degrees, Multiset.count_map]
  change (Finset.univ.filter (fun j : Index e x y => (a,b) = j.1)).card = _
  rw [← Fintype.card_subtype,Fintype.card_congr (fibre (a,b)),Fintype.card_fin]

omit [FiniteDimensional ℝ L] in
theorem sum_symmetric (s : ∀ i j, P.count (i,j) = P.count (j,i)) : P.sum.1 = P.sum.2 := by
  have eq : P.map Prod.swap = P := by
    apply Multiset.ext.mpr
    rintro ⟨a,b⟩
    exact (Multiset.count_map_eq_count' Prod.swap P Prod.swap_injective (b,a)).trans (s b a)
  have f (m : Multiset Parity.Degree) : (m.map Prod.swap).sum.1 = m.sum.2 := by
    induction m using Multiset.induction_on with
    | empty => rfl
    | cons p m ih => simp [ih]
  exact (congrArg (fun m : Multiset Parity.Degree => m.sum.1) eq).symm.trans (f P)

end QINilpotent.PaperII.Bigrading
