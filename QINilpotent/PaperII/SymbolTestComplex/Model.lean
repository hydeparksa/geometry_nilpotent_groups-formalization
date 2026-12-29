module

public import QINilpotent.PaperII.SymbolTestHighest.Theorem
public import QINilpotent.PaperII.SymbolTestComplex.Dual

/-! A real homology model with the quotient metric on words. Complex cohomology is its complex-valued dual. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {u' v' : M} {w : M →ₗ[ℝ] ℂ} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}

structure Cohomology (H : Stratified e D i c) (n q : ℕ) (M : Type*)
    [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M] where
  ρ : Rep (fullGroup H.horizontal) M
  cls : cycles e D n q →ₗ[ℝ] M
  onto : Function.Surjective cls
  kernel : ∀ C, cls C = 0 ↔ C.val ∈ boundaries H n q
  transform : ∀ ⦃a A⦄ (m : Realises H a A) C,
    cls ⟨pushChain A _ C.val,push_cycle m C.property⟩ = ρ.act (operator a) (cls C)
  test : ∀ l : Dual ℝ M, ∃ τ ∈ cocycles H (n+1) q, ∀ C, l (cls C) = C.val τ

theorem cohomology (p : PolarGroup (fullGroup H.horizontal)) (n q : ℕ) :
    ∃ (M : Type uv) (_ : NormedAddCommGroup M) (_ : InnerProductSpace ℝ M)
      (_ : FiniteDimensional ℝ M), Nonempty (Cohomology H n q M) := by
  obtain ⟨W,ng,ip,fd,σ,b,d⟩ := words_exist e i c
  let l := classOf H (d.surjective H) n q
  refine ⟨classes H b n q,inferInstance,inferInstance,inferInstance,
    ⟨representation p d n q,l,class_surjective _ _ _ _,class_zero _ _,
      fun _ _ m => class_equivariant p d m,?_⟩⟩
  intro r
  obtain ⟨τ,a,t⟩ := dual_form r
  refine ⟨τ,a,fun C => ?_⟩
  rw [t]
  exact LinearMap.congr_fun (class_eval H (d.surjective H) C) ⟨τ,a⟩

namespace Cohomology
variable (R : Cohomology H n q M)

noncomputable def project (P : Gauge H n) : Chain L (n+1) →ₗ[ℝ] M :=
  R.cls.comp ((P.P.comp (cut H _ q)).codRestrict (cycles e D n q)
    fun C => ⟨Gauge.cycle P _,P.degree (cut_degree H q C)⟩)

theorem project_on (P : Gauge H n) (d : B ∈ cycles e D n q) :
    R.project P B = R.cls ⟨B,d⟩ := by
  apply congrArg R.cls
  apply Subtype.ext
  change P.P (cut H _ q B) = B
  rw [cut_on H d.2,Gauge.identity P d.1]

theorem project_onto (P : Gauge H n) : Function.Surjective (R.project P) := by
  intro v
  obtain ⟨B,rfl⟩ := R.onto v
  exact ⟨B.val,R.project_on P B.property⟩

theorem project_push (P : Gauge H n) (m : Realises H a A) (B : Chain L (n+1)) :
    R.project P (pushChain A _ B) = R.ρ.act (operator a) (R.project P B) := by
  unfold project
  rw [LinearMap.comp_apply,LinearMap.comp_apply,← R.transform m]
  apply congrArg R.cls
  apply Subtype.ext
  change P.P (cut H _ q (pushChain A _ B)) = pushChain A _ (P.P (cut H _ q B))
  rw [cut_natural m,P.comm m]

theorem project_op (P : Gauge H n) {A : V →L[ℝ] V}
    (m : A ∈ operators (fullGroup H.horizontal)) (B : Chain L (n+1)) :
    R.project P (pushChain (extend H A) _ B) = R.ρ.act A (R.project P B) := by
  obtain ⟨a,r,rfl⟩ := m
  exact R.project_push P (extend_realises H r) B

end Cohomology

end SymbolTest

end QINilpotent.PaperII
