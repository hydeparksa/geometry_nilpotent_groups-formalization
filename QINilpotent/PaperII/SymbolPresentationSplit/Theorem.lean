module

public import QINilpotent.PaperII.SymbolPresentationSplit.Domain

/-! Equivariant splittings exist in every finite degree, and their lifts generate the defining ideal. -/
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

structure Splitting (H : Stratified e D i c) (q : ℕ) where
  rep : Relations H q →ₗ[ℂ] source H q
  projects : ∀ z, (smaller H q).mkQ (rep z) = z
  intertwines : ∀ m X, ∀ b : Mode.Available m H X, ∀ z,
    rep (Mode.onRelations H q b z) = Mode.onSource H q b (rep z)

theorem Splitting.derivation (s : Splitting H q) (b : X' ∈ algebraC (fullGroup H.horizontal))
    (z : Relations H q) :
    s.rep (relAction H q b z) = sourceAction H q b (s.rep z) :=
  s.intertwines .infinitesimal X' b z

theorem Splitting.group (s : Splitting H q) (b : A ∈ operators (fullGroup H.horizontal))
    (z : Relations H q) :
    (s.rep (Mode.onRelations H q (m := .group) (X' := inc A) ⟨A,b,rfl⟩ z)).val =
      substitution H (inc A) (s.rep z).val :=
  congrArg Subtype.val (s.intertwines .group (inc A) ⟨A,b,rfl⟩ z)

theorem splitting (p : PolarGroup (fullGroup H.horizontal)) (q : ℕ) :
    Nonempty (Splitting H q) := by
  obtain ⟨E,ng,ip,fd,⟨A⟩⟩ := covered H q
  obtain ⟨j,r,h⟩ := orthogonal_section A.quotient A.quotient_surjective
  refine ⟨⟨A.ontoSource.comp j,r,?_⟩⟩
  intro m X t z
  rw [LinearMap.comp_apply,LinearMap.comp_apply,← A.restrict_commute]
  exact congrArg A.ontoSource (h _ _ (A.restrict_ad t (t.star p)) (A.restrict_kernel (t.star p))
    _ (A.restrict_quotient t) z).symm

theorem equivariant_generators (p : PolarGroup (fullGroup H.horizontal)) :
    ∃ s : ∀ q, Splitting H q,
      LieSubmodule.lieSpan ℂ (Free (Vec V)) {f | ∃ q z, ((s q).rep z).val = f} = ideal H := by
  let s := fun q => (splitting p q).some
  exact ⟨s,lifted_generators (fun q => (s q).rep) (fun q => (s q).projects)⟩

theorem part_finite (H : Stratified e D i c) (q : ℕ) :
    FiniteDimensional ℂ (part (Vec V) q) := by
  obtain ⟨E,ng,ip,fd,⟨A⟩⟩ := covered H q
  exact A.finite_part

end SymbolComplex.Presentation

end QINilpotent.PaperII
