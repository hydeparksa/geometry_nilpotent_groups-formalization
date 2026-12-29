module

public import QINilpotent.PaperII.FirstRow.Kernel

/-! The good vectors span an invariant space. Once they generate
the base row we can use the graph kernel test in an actual basis. -/
@[expose] public section
namespace QINilpotent.PaperII.FirstRow
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Loss FaceOrbit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
    {W : Type*} [AddCommGroup W] [Module ℝ W] {j l z : W} {π : (T →ₗ[ℝ] ℝ) →ₗ[ℝ] W}
variable {d : System G T W} {u : d.indices}

def goodSpace (d : System G T W) (j : W) :=
  Submodule.span ℝ {x ∈ d.row 0 | Good d j x}

theorem Internal.good (h : Internal d X) (j : W) : X ∈ preserving (goodSpace d j) := by
  change goodSpace d j ≤ (goodSpace d j).comap X.toLinearMap
  apply Submodule.span_le.mpr
  rintro x ⟨m,a⟩
  have t := (flow_deriv_zero X).clm_apply (hasDerivAt_const (0 : ℝ) x)
  rw [map_zero,add_zero] at t
  change X x ∈ goodSpace d j
  exact deriv_mem t (.of_forall fun s => Submodule.subset_span
    ⟨preserves_flow h.row s _ m,Good.flow a h s⟩)

theorem span_top (h : d.row 0 ≤ goodSpace d j) :
    Submodule.span ℝ {x : d.row 0 | Good d j x.val} = ⊤ := by
  apply Submodule.map_injective_of_injective (f := (d.row 0).subtype) (Submodule.subtype_injective _)
  rw [Submodule.map_top,Submodule.range_subtype,Submodule.map_span]
  refine le_antisymm (Submodule.span_le.mpr ?_) (h.trans (Submodule.span_mono ?_))
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  rintro x ⟨m,p⟩
  exact ⟨⟨x,m⟩,p,rfl⟩

theorem basis (h : d.row 0 ≤ goodSpace d j) (n : 2 ≤ finrank ℝ (d.row 0)) :
    ∃ k, ∃ b : Basis (Fin (k+1)) ℝ (d.row 0), ∀ i, GraphLabel.Kernel (maps d j) (b i) := by
  obtain ⟨t,a,_,s,l⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ
    {x : d.row 0 | Good d j x.val}
  let v : t → d.row 0 := Subtype.val
  have i : LinearIndependent ℝ v := l
  have q : range v = (t : Set (d.row 0)) := Set.ext fun x => ⟨by
    rintro ⟨z,rfl⟩; exact z.property,fun m => ⟨⟨_,m⟩,rfl⟩⟩
  let b := Basis.mk i (by rw [q,s,span_top h])
  let k := finrank ℝ (d.row 0) - 1
  let e : t ≃ Fin (k+1) := Fintype.equivFinOfCardEq
    ((finrank_eq_card_basis b).symm.trans (by unfold k; omega))
  refine ⟨k,b.reindex e,fun z => ?_⟩
  rw [Basis.reindex_apply,show b _ = _ from Basis.mk_apply _ _ _]
  exact Good.kernel _ (a (e.symm z).property)

end QINilpotent.PaperII.FirstRow
