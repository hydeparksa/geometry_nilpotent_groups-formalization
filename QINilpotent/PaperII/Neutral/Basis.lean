module

public import Mathlib.Data.Fin.Tuple.Sort
public import QINilpotent.PaperII.Neutral.Determinant

/-! Choosing a frame of homogeneous eigenvectors in increasing degree. -/
@[expose] public section
namespace QINilpotent.PaperII.Neutral
open Module Forms Homology Cut Set
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {m n s : ℕ} {x y : L} {M N P : Submodule ℝ L}
    {C : Chain L n} {u : Fin n → L} {p : Fin s → L}
    {G V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    {A : L →L[ℝ] L} {r t : ℝ} {w : Fin s → ℝ} {W : Submodule ℝ L}

theorem basis_in {U : Set L} (h : Submodule.span ℝ U = P) :
    ∃ b : Basis (Fin (finrank ℝ P)) ℝ P, ∀ j, (b j : L) ∈ U := by
  classical
  obtain ⟨S,hs,eq,hi⟩ := exists_linearIndependent ℝ U
  have he : Submodule.span ℝ (range (Subtype.val : S → L)) = P := by
    simpa using eq.trans h
  clear h
  subst P
  let : Finite S := hi.finite
  let : Fintype S := Fintype.ofFinite _
  let b := Basis.span hi
  let f := Fintype.equivOfCardEq ((finrank_eq_card_basis b).symm.trans (Fintype.card_fin _).symm)
  refine ⟨b.reindex f, fun j => ?_⟩
  rw [b.reindex_apply]
  unfold b
  rw [Basis.coe_span_apply]
  exact hs (f.symm j).property

omit [FiniteDimensional ℝ L] in
theorem frame_basis (b : Basis (Fin s) ℝ P) : frame (P.subtype ∘ b) = P := by
  rw [frame,range_comp,Submodule.span_image,b.span_eq,Submodule.map_subtype_top]

omit [FiniteDimensional ℝ L] in
theorem independent_basis (b : Basis (Fin s) ℝ P) : LinearIndependent ℝ (P.subtype ∘ b) :=
  b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr P.subtype_injective)

noncomputable def directions (e : ExpChart G L) (i : V →ₗ[ℝ] L) (A : L →L[ℝ] L)
    (M : Submodule ℝ L) (S : Set ℝ) :=
  {x : L | x ∈ M ∧ (∃ d, x ∈ stratum e i d) ∧ ∃ t ∈ S, x ∈ eig A t}

theorem ordered_basis (hp : Submodule.span ℝ (directions e i A M (Ioi 0)) = P) :
    ∃ (b : Basis (Fin (finrank ℝ P)) ℝ P) (d : Fin (finrank ℝ P) → ℕ)
      (w : Fin (finrank ℝ P) → ℝ), Monotone d ∧ (∀ j, (b j : L) ∈ stratum e i (d j)) ∧
        Positive A (P.subtype ∘ b) w := by
  obtain ⟨b,hb⟩ := basis_in hp
  choose d hd using fun j => (hb j).2.1
  choose w hw he using fun j => (hb j).2.2
  let f := _root_.Tuple.sort d
  refine ⟨b.reindex f.symm,d ∘ f,w ∘ f,_root_.Tuple.monotone_sort d,?_,fun j => hw (f j),?_⟩
  · intro j
    rw [Basis.reindex_apply]
    exact hd (f j)
  · intro j
    simp only [Function.comp_apply,Basis.reindex_apply]
    exact he (f j)

end QINilpotent.PaperII.Neutral
