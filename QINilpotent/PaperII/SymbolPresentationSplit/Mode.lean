module

public import QINilpotent.PaperII.SymbolPresentationSplit.Naturality

/-! Infinitesimal and full equivariance use the same perpendicular section. -/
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
    {x y : Vec L} {f g : Free (Vec V)}
variable {a : V ≃ₗ[ℝ] V} {A : V →L[ℝ] V}

inductive Mode
  | infinitesimal
  | group

namespace Mode

variable {m : Mode}

noncomputable def act (m : Mode) (H : Stratified e D i c) (X : Vec (V →L[ℝ] V)) :
    End ℂ (Free (Vec V)) :=
  match m with
  | .infinitesimal => freeAction H X
  | .group => (substitution H X).toLinearMap

theorem on_generator (m : Mode) (H : Stratified e D i c) (X : Vec (V →L[ℝ] V)) (x : Vec V) :
    m.act H X (generator _ x) = generator _ (dv H X x) := by
  cases m with
  | infinitesimal => exact free_generator _ _ _
  | group => exact substitution_gen _ _ _

def Available (m : Mode) (H : Stratified e D i c) (X : Vec (V →L[ℝ] V)) :=
  match m with
  | .infinitesimal => X ∈ algebraC (fullGroup H.horizontal)
  | .group => ∃ A ∈ operators (fullGroup H.horizontal), inc A = X

theorem Available.star (p : PolarGroup (fullGroup H.horizontal))
    (v : m.Available H X') : m.Available H (starOp X') := by
  cases m with
  | group =>
    obtain ⟨_,⟨a,t,rfl⟩,rfl⟩ := v
    exact ⟨_,p.transpose t,(starOp_inc _).symm⟩
  | infinitesimal =>
    refine sub_induction (motive := fun Z => starOp Z ∈ algebraC (fullGroup H.horizontal)) v ?_ ?_ ?_
    · intro X u
      rw [starOp_inc]
      exact mem_inc.mpr (stable_alg (closed_full H) p u)
    · intro X Y a b
      rw [starOp_add]
      exact Submodule.add_mem _ a b
    intro t X a
    rw [starOp_smul]
    exact Submodule.smul_mem _ _ a

theorem Available.source (v : m.Available H X') (t : f ∈ Presentation.source H q) :
    m.act H X' f ∈ Presentation.source H q := by
  cases m with
  | infinitesimal => exact ⟨ideal_action H v t.1,derivation_preserves _ t.2⟩
  | group =>
    obtain ⟨A,u,rfl⟩ := v
    exact ⟨substitution_ideal H u t.1,substitution_part H _ t.2⟩

theorem Available.brackets (v : m.Available H X') (t : f ∈ Presentation.brackets H) :
    m.act H X' f ∈ Presentation.brackets H := by
  cases m with
  | infinitesimal => exact bracket_action H v t
  | group =>
    obtain ⟨A,u,rfl⟩ := v
    exact substitution_brackets H u t

noncomputable def onSource (H : Stratified e D i c) (q : ℕ) (v : m.Available H X') :
    End ℂ (source H q) :=
  (m.act H X').restrict (fun _ t => v.source t)

noncomputable def onRelations (H : Stratified e D i c) (q : ℕ) (v : m.Available H X') :
    End ℂ (Relations H q) :=
  (smaller H q).mapQ (smaller H q) (onSource H q v) (fun _ t => v.brackets t)

theorem onRelations_mk (v : m.Available H X') (z : source H q) :
    onRelations H q v ((smaller H q).mkQ z) = (smaller H q).mkQ (onSource H q v z) := rfl

end Mode

end SymbolComplex.Presentation

end QINilpotent.PaperII
