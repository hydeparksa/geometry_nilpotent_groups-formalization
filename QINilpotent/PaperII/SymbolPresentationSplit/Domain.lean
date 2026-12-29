module

public import QINilpotent.PaperII.SymbolPresentationSplit.Cover
public import QINilpotent.PaperII.SymbolPresentationSplit.Section

/-! The inverse image of the relation subspace is stable under every required action. -/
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
namespace Cover
variable (A : Cover H q E) {m : Mode}

noncomputable abbrev domain := (source H q).comap A.ev

noncomputable def ontoSource : A.domain →ₗ[ℂ] source H q :=
  A.ev.restrict (fun _ s => s)

theorem ontoSource_surjective : Function.Surjective A.ontoSource := by
  intro z
  obtain ⟨y,e⟩ := show z.val ∈ A.ev.range by rw [A.range]; exact z.property.2
  exact ⟨⟨y,show A.ev y ∈ source H q by rw [e];exact z.property⟩,Subtype.ext e⟩

noncomputable abbrev quotient := (smaller H q).mkQ.comp A.ontoSource

theorem quotient_surjective : Function.Surjective A.quotient :=
  (smaller H q).mkQ_surjective.comp A.ontoSource_surjective

noncomputable def restrict (v : m.Available H X') : End ℂ A.domain :=
  (A.move m X').restrict (fun u t => show A.ev (A.move m X' u) ∈ source H q by
    rw [A.commute]
    exact v.source t)

theorem restrict_commute (v : m.Available H X') (u : A.domain) :
    A.ontoSource (A.restrict v u) = Mode.onSource H q v (A.ontoSource u) :=
  Subtype.ext (A.commute m X' u.val)

theorem restrict_quotient (v : m.Available H X') (u : A.domain) :
    A.quotient (A.restrict v u) = Mode.onRelations H q v (A.quotient u) := by
  rw [quotient,LinearMap.comp_apply,LinearMap.comp_apply,A.restrict_commute,Mode.onRelations_mk]

theorem restrict_kernel (v : m.Available H X') (u : A.domain) (t : u ∈ A.quotient.ker) :
    A.restrict v u ∈ A.quotient.ker := by
  rw [LinearMap.mem_ker,A.restrict_quotient,LinearMap.mem_ker.mp t,map_zero]

theorem restrict_ad (v : m.Available H X') (b : m.Available H (starOp X')) (u w : A.domain) :
    inner ℂ (A.restrict v u) w = inner ℂ u (A.restrict b w) :=
  A.ad m X' u.val w.val

theorem finite_part [FiniteDimensional ℂ E] (A : Cover H q E) :
    FiniteDimensional ℂ (part (Vec V) q) := by
  rw [← A.range]
  infer_instance

end Cover

end SymbolComplex.Presentation

end QINilpotent.PaperII
