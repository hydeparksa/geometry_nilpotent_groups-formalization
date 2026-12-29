module

public import QINilpotent.PaperII.SymbolLossRelation.Theorem
public import QINilpotent.PaperII.Relation.Horizontal

/-! The two smallest degrees of a defining relation. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolLoss
open SymbolTest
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
    {b₁ : V ≃ₗ[ℝ] V} {A₁ : L →L[ℝ] L}
variable {M : Type uv} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {r s : M} {w : M →ₗ[ℝ] ℂ} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}
    {R : Cohomology H 1 q M} {d : Line Y μ}
    {X U : V →L[ℝ] V} {B₂ : Chain L 2}
    {C₁ : Chain L 1} {C₃ : Chain L 3}
    {ξ : L →L[ℝ] ℝ}
variable (g : Generated (fullGroup H.horizontal) Y μ)

include g

theorem boundaries_two (b : Pure H μ 2 δ B₂) (w : B₂ ∈ boundaries H 1 2) : B₂ = 0 := by
  obtain ⟨C,p,rfl⟩ := lift_boundary g b w
  have n : C ∈ (⊥ : Submodule ℝ _) := by
    refine atom_three g p _ ?_
    intros
    omega
  rw [show C = 0 from n,map_zero]

theorem Full.two (h : Full H) (b : Pure H μ 2 δ B₂) (a : Cycle e B₂) : B₂ = 0 := by
  apply ContinuousLinearMap.ext
  intro τ
  obtain ⟨l,r⟩ := h (τ.compContinuousLinearMap i.toContinuousLinearMap)
  let ξ := Relation.cov l.toContinuousLinearMap
  let E : Submodule ℝ (Chain L 2) :=
    { carrier := {C | C τ = -C (ce e ξ)}
      zero_mem' := by simp
      add_mem' := by
        intro C D p q
        change C τ = -C (ce e ξ) at p
        change D τ = -D (ce e ξ) at q
        change C τ + D τ = -(C (ce e ξ) + D (ce e ξ))
        rw [p,q,neg_add]
      smul_mem' := by
        intro r C p
        change C τ = -C (ce e ξ) at p
        change r • C τ = -(r • C (ce e ξ))
        rw [p,smul_neg] }
  have m : B₂ ∈ E := by
    refine atom_two g b _ ?_
    intro j κ x k ν y p q t _
    obtain rfl : j = 0 := by omega
    obtain rfl : k = 0 := by omega
    cases p with
    | @start _ u hu =>
      cases q with
      | @start _ v hv =>
        change τ ![i u,i v] = -(ce e (Relation.cov l.toContinuousLinearMap)) ![i u,i v]
        rw [Relation.ce_cov H,neg_neg]
        have eq : i.toContinuousLinearMap ∘ ![u,v] = ![i u,i v] := funext fun j => by fin_cases j <;> rfl
        rw [← eq,← ContinuousAlternatingMap.compContinuousLinearMap_apply]
        exact (r u v).symm
  change B₂ τ = -B₂ (ce e ξ) at m
  rw [m,a,neg_zero]
  rfl

theorem Occurs.quadratic (d : Line Y μ) (h : Quadratic H Y μ)
    (s : δ ∈ nodes (fullGroup H.horizontal) Y) (o : Occurs H μ q δ) : q = 2 := by
  obtain ⟨B,b,n⟩ := o.witness
  by_contra v
  apply n
  change B ∈ (⊥ : Submodule ℝ _)
  refine simple_span g d s b _ ?_
  intro _ j t w m
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  rw [shift_right,h δ s _ d.top _ m,map_zero,map_zero]
  exact Submodule.zero_mem _

theorem Occurs.cubic (d : Line Y μ) (full : Full H) (h : Cubic H Y μ)
    (s : δ ∈ nodes (fullGroup H.horizontal) Y) (o : Occurs H μ q δ) : q = 3 := by
  obtain ⟨B,b,a,n⟩ := o
  have n₀ : B ≠ 0 := fun p => n (p.symm ▸ (boundaries H 1 q).zero_mem)
  have l := two_minimum g b n₀
  have m : q ≠ 2 := by
    rintro rfl
    exact n₀ (full.two g b a)
  by_contra v
  apply n₀
  change B ∈ (⊥ : Submodule ℝ _)
  refine simple_span g d s b _ ?_
  intro _ j t w u
  obtain ⟨k,rfl⟩ : ∃ k, j = k+1+1 := ⟨j-2,by omega⟩
  rw [shift_right,shift_right,h δ s _ d.top _ u,map_zero,map_zero]
  exact Submodule.zero_mem _

end SymbolLoss

end QINilpotent.PaperII
