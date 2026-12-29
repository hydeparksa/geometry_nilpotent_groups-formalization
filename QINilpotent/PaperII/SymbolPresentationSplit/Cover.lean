module

public import QINilpotent.PaperII.SymbolPresentationSplit.Tensor
public import QINilpotent.PaperII.SymbolPresentationSplit.Mode

/-! Each homogeneous piece is an equivariant quotient of a finite-dimensional Hermitian module. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Presentation
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {j k r q : ℕ}
    {X' Y' : Vec (V →L[ℝ] V)}
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

structure Cover (H : Stratified e D i c) (q : ℕ) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  ev : E →ₗ[ℂ] Free (Vec V)
  range : ev.range = part (Vec V) q
  move : Mode → Vec (V →L[ℝ] V) → End ℂ E
  ad : ∀ m X u v, inner ℂ (move m X u) v = inner ℂ u (move m (starOp X) v)
  commute : ∀ m X u, ev (move m X u) = Mode.act m H X (ev u)

noncomputable def Cover.next (t : 0 < q) (A : Cover H 1 E) (B : Cover H q F) :
    Cover H (q+1) (E ⊗[ℂ] F) where
  ev := join A.ev B.ev
  range := join_range t A.range B.range
  move m X := match m with
    | .infinitesimal => actTensor (A.move m X) (B.move m X)
    | .group => TensorProduct.map (A.move m X) (B.move m X)
  ad m X := by
    cases m with
    | infinitesimal => exact actTensor_adjoint (A.ad _ X) (B.ad _ X)
    | group => exact map_adjoint (A.ad _ X) (B.ad _ X)
  commute m X u := by
    induction u using TensorProduct.inductionOn with
    | tmul x y =>
      cases m with
      | infinitesimal =>
        dsimp only
        rw [actTensor_tmul,map_add,join_tmul,join_tmul,join_tmul,A.commute,B.commute]
        exact (free_bracket _ _ _ _).symm
      | group =>
        dsimp only
        rw [TensorProduct.map_tmul,join_tmul,join_tmul,A.commute,B.commute]
        exact (LieHom.map_lie (substitution H X) _ _).symm
    | add x y a b => rw [map_add,map_add,a,b,map_add,map_add]

noncomputable abbrev metric (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    InnerProductSpace.Core ℂ (Vec V) where
  inner x y := (euclid V).h x y
  conj_inner_symm x y := (euclid V).h_sym y x
  re_inner_nonneg x := (euclid V).h_nonneg x
  add_left x y z := by rw [RealPair.h_add,LinearMap.add_apply]
  smul_left x y r := by rw [RealPair.h_smul,LinearMap.smul_apply,smul_eq_mul]
  definite x h := of_not_not fun n => (euclid V).h_ne n h

def HasCover (H : Stratified e D i c) (q : ℕ) :=
  ∃ E : Type uv, ∃ (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (_ : FiniteDimensional ℂ E), Nonempty (Cover H q E)

theorem covered (H : Stratified e D i c) (q : ℕ) : HasCover H q := by
  let : NormedAddCommGroup (Vec V) := (metric V).toNormedAddCommGroup
  let : InnerProductSpace ℂ (Vec V) := InnerProductSpace.ofCore (metric V).toCore
  let A : Cover H 1 (Vec V) := {
    ev := generator _
    range := gen_range _
    move _ := dv H
    ad _ := dv_adj H
    commute := fun m X u => (m.on_generator H X u).symm
  }
  induction q with
  | zero =>
    exact ⟨Vec V,_,_,inferInstance,⟨⟨0,by rw [LinearMap.range_zero,part_zero],
      A.move,A.ad,fun m X u => (map_zero (m.act H X)).symm⟩⟩⟩
  | succ q ih =>
    rcases Nat.eq_zero_or_pos q with rfl|v
    · exact ⟨Vec V,_,_,inferInstance,⟨A⟩⟩
    obtain ⟨F,ng,ip,fd,⟨B⟩⟩ := ih
    exact ⟨Vec V ⊗[ℂ] F,_,_,inferInstance,⟨A.next v B⟩⟩

end SymbolComplex.Presentation

end QINilpotent.PaperII
