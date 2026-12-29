module

public import QINilpotent.PaperII.SymbolTestWeight.Dual
public import QINilpotent.PaperII.Homology.Quotient

/-! Equivariant splittings on chains obtained from the quotient of the word
model. In particular components of a boundary lift in the same bidegree. -/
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

abbrev Chains (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L] (n : ℕ) :=
  Chain L (n+1)

def StableChain (H : Stratified e D i c) (S : Submodule ℝ (Chains L n)) :=
  ∀ ⦃a A⦄, Realises H a A → ∀ ⦃C⦄, C ∈ S → pushChain A _ C ∈ S

structure Projection (H : Stratified e D i c) (S : Submodule ℝ (Chains L n)) where
  P : End ℝ (Chains L n)
  mem : ∀ C, P C ∈ S
  fixes : ∀ ⦃C⦄, C ∈ S → P C = C
  comm : ∀ ⦃a A⦄, Realises H a A → ∀ C, P (pushChain A _ C) = pushChain A _ (P C)

variable {S : Submodule ℝ (Chains L n)}

theorem factor_add {R S Z : Type*} [AddCommMonoid R] [Module ℝ R]
    [AddCommMonoid S] [Module ℝ S] [AddCommMonoid Z] [Module ℝ Z]
    {f : R →ₗ[ℝ] S} {g : R →ₗ[ℝ] Z} (h : f.ker ≤ g.ker) :
    ∃ k : S →ₗ[ℝ] Z, ∀ x, k (f x) = g x := by
  let _ : AddCommGroup R := Module.addCommMonoidToAddCommGroup ℝ
  let _ : AddCommGroup S := Module.addCommMonoidToAddCommGroup ℝ
  let _ : AddCommGroup Z := Module.addCommMonoidToAddCommGroup ℝ
  exact factor h

theorem from_source {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (p : PolarGroup (fullGroup H.horizontal))
    (ρ : Rep (fullGroup H.horizontal) E) (q : E →ₗ[ℝ] Chains L n) (f : Function.Surjective q)
    (inv : Invariant ρ (S.comap q))
    (eq : ∀ ⦃a A⦄, Realises H a A → ∀ x, q (ρ.act (operator a) x) = pushChain A _ (q x)) :
    Nonempty (Projection H S) := by
  let U := S.comap q
  have k : q.ker ≤ (q.comp U.starProjection.toLinearMap).ker := by
    intro x hx
    have m : x ∈ U := by
      change q x ∈ S
      rw [show q x = 0 from hx]
      exact S.zero_mem
    change q (U.starProjection x) = 0
    rw [Submodule.starProjection_eq_self_iff.mpr m]
    exact hx
  obtain ⟨P,t⟩ := factor_add k
  change ∀ x, P (q x) = q (U.starProjection x) at t
  refine ⟨P,?_,?_,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := f x
    rw [t]
    exact U.starProjection_apply_mem _
  · intro x
    obtain ⟨y,rfl⟩ := f x
    intro m
    rw [t,Submodule.starProjection_eq_self_iff.mpr (show y ∈ U from m)]
  · intro a A m C
    obtain ⟨y,rfl⟩ := f C
    rw [← eq m,t,t,← eq m]
    exact congrArg q (inv.projection p (mem_operators.mpr (m.mem H)) y).symm

theorem projection (p : PolarGroup (fullGroup H.horizontal)) (h : StableChain H S) :
    Nonempty (Projection H S) := by
  obtain ⟨W,ng,ip,fd,σ,b,d⟩ := words_exist e i c
  exact from_source p (ofAction _ (σ.exterior (n+1))) (chain b (n+1))
    (chain_surjective (d.surjective H) _) (lifted_invariant H d S h)
    (fun _ _ m => equivariant d m)

theorem Projection.degree (P : Projection H S) (h : chainWeight e D j B) :
    chainWeight e D j (P.P B) := by
  intro r hr
  obtain ⟨a,ma,m⟩ := scalar_blocks H r hr
  have z : Realises H a (D.linear e r) := by
    rw [← extend_dilation H hr,← m]
    exact extend_realises H ma
  have t : pushChain (D.linear e r) _ B = r^j • B := ContinuousLinearMap.ext (h r hr)
  have d := P.comm z B
  rw [t,map_smul] at d
  exact DFunLike.congr_fun d.symm

theorem Projection.pure (P : Projection H S) (g : Generated (fullGroup H.horizontal) Y μ)
    (h : Pure H μ j δ B) : Pure H μ j δ (P.P B) := by
  refine ⟨P.degree h.1,fun Z => ?_⟩
  obtain ⟨_,m⟩ := toral_realises g Z
  rw [← P.comm m,h.2 Z,map_smul]

end SymbolTest

end QINilpotent.PaperII
