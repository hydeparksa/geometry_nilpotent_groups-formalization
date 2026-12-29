module

public import QINilpotent.PaperII.SymbolTestWeight.Bigrading

/-! A basis simultaneously homogeneous for the two gradings. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L}

def letters (H : Stratified e D i c) (Y : T) (μ : T →ₗ[ℝ] ℝ) :=
  {x : L | ∃ j δ, Letter H μ j δ x ∧ δ ∈ cone H Y}

theorem first_letters (g : Generated (fullGroup H.horizontal) Y μ) (u : V) :
    i u ∈ Submodule.span ℝ (letters H Y μ) := by
  suffices Submodule.span ℝ (vectors (fullGroup H.horizontal) μ
      (nodes (fullGroup H.horizontal) Y)) ≤ (Submodule.span ℝ (letters H Y μ)).comap i by
    rw [g.words] at this
    exact this (Submodule.mem_top : u ∈ (⊤ : Submodule ℝ _))
  refine Submodule.span_le.mpr ?_
  rintro v ⟨ν,h⟩
  exact Submodule.subset_span ⟨_,_,letter_of_weight g h.weight,h.loss⟩

theorem letters_span (g : Generated (fullGroup H.horizontal) Y μ) :
    Submodule.span ℝ (letters H Y μ) = ⊤ := by
  apply H.eq_top (first_letters g)
  intro v x hx
  let S := Submodule.span ℝ (letters H Y μ)
  have f {a : L} (ha : a ∈ letters H Y μ) : e.ad a x ∈ S := by
    obtain ⟨j,δ,m,d⟩ := ha
    suffices S ≤ S.comap (e.ad a).toLinearMap from this hx
    refine Submodule.span_le.mpr ?_
    rintro y ⟨k,κ,b,l⟩
    exact Submodule.subset_span ⟨_,_,m.ad g b,(cone H Y).add_mem d l⟩
  have t : S ≤ S.comap (e.ad.flip x).toLinearMap := Submodule.span_le.mpr
    (fun _ m => f m)
  exact t (first_letters g v)

structure Frame (H : Stratified e D i c) (Y : T) (μ : T →ₗ[ℝ] ℝ) where
  basis : Basis (Fin (finrank ℝ L)) ℝ L
  level : Fin (finrank ℝ L) → ℕ
  loss : Fin (finrank ℝ L) → (T →ₗ[ℝ] ℝ)
  letter : ∀ j, Letter H μ (level j) (loss j) (basis j)
  positive : ∀ j, loss j ∈ cone H Y

theorem frame (g : Generated (fullGroup H.horizontal) Y μ) : Nonempty (Frame H Y μ) := by
  classical
  obtain ⟨S,hs,eq,hi⟩ := exists_linearIndependent ℝ (letters H Y μ)
  have he : ⊤ ≤ Submodule.span ℝ (range (Subtype.val : S → L)) := by
    simpa using (eq.trans (letters_span g)).ge
  let b := Basis.mk hi he
  let : Finite S := hi.finite
  let : Fintype S := Fintype.ofFinite _
  let f := Fintype.equivOfCardEq ((finrank_eq_card_basis b).symm.trans (Fintype.card_fin _).symm)
  have a (k) : (b.reindex f) k ∈ letters H Y μ := by
    rw [Basis.reindex_apply,Basis.mk_apply]
    exact hs (f.symm k).property
  choose j δ h using a
  exact ⟨b.reindex f,j,δ,fun k => (h k).1,fun k => (h k).2⟩

end SymbolTest

end QINilpotent.PaperII
