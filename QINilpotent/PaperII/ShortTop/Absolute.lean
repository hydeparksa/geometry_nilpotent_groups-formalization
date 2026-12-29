module

public import QINilpotent.PaperII.ShortTop.Centre

/-! The second assertion of short:line. In real and imaginary coordinates, a complex invariant subspace is stable under quarter turns and the diagonal action of the derived algebra. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Variation MatrixGroup Orbit Retract Adapted Roots
open QINilpotent.PaperII.Span Strings Diagram Parabolic
open Stratified Admissible Flow
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {M : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X W : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {Y : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {P Q : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}

theorem absolute (p : Generated M Y μ) (l : finrank ℝ (hSpace T μ) = 1)
    (U : Submodule ℝ (V × V))
    (j : ∀ x y, (x,y) ∈ U → (-y,x) ∈ U)
    (h : ∀ X ∈ derived (alg M), ∀ x y, (x,y) ∈ U → (X x,X y) ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  have act (X) (a : X ∈ alg M) (x y : V) (m : (x,y) ∈ U) : (X x,X y) ∈ U := by
    obtain ⟨A,b,B,c,rfl⟩ := centre_parts (closed_alg p.closed) (stable_alg p.closed p.polar) a
    obtain ⟨t,rfl⟩ := scalar p l b
    exact U.add_mem (U.smul_mem t m) (h _ c _ _ m)
  let F := U.comap (LinearMap.inl ℝ V V)
  have f : alg M ≤ preserving F := by
    intro X a x m
    change (X x,0) ∈ U
    simpa only [map_zero] using act _ a x 0 m
  have top (x : V) (m : (x,0) ∈ U) (n : x ≠ 0) : U = ⊤ := by
    have r := real_simple p l f (show x ∈ F from m) n
    have left (v : V) : (v,0) ∈ U := show v ∈ F from r.ge Submodule.mem_top
    refine top_unique ?_
    rintro ⟨v,w⟩ _
    simpa using U.add_mem (left v) (j w 0 (left w))
  by_cases r : ∃ x : V, (x,0) ∈ U ∧ x ≠ 0
  · obtain ⟨x,m,n⟩ := r
    exact .inr (top x m n)
  push Not at r
  have right (v : V) (m : (0,v) ∈ U) : v = 0 := neg_eq_zero.mp (r _ (j _ _ m))
  by_cases zero : U = ⊥
  · exact .inl zero
  right
  let E := U.map (LinearMap.fst ℝ V V)
  have t : alg M ≤ preserving E := by
    rintro X a _ ⟨⟨x,y⟩,m,rfl⟩
    exact ⟨_,act _ a _ _ m,rfl⟩
  obtain ⟨⟨v,w⟩,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot zero
  have nv : v ≠ 0 := by
    rintro rfl
    exact n (Prod.ext rfl (right _ m))
  have b := real_simple p l t (show v ∈ E from ⟨_,m,rfl⟩) nv
  obtain ⟨x,k,z⟩ := mem_weights.mp p.highest.occurs
  obtain ⟨⟨v,y⟩,a,e⟩ := (show x ∈ U.map (LinearMap.fst ℝ V V) from b.ge Submodule.mem_top)
  change v = x at e
  subst v
  have q : y ∈ hSpace T μ := by
    refine mem_hSpace.mpr (fun Z => sub_eq_zero.mp (right _ ?_))
    have s := U.sub_mem (act _ (p.torus.le Z.property) _ _ a) (U.smul_mem (μ Z) a)
    simpa only [Prod.mk_sub_mk,Prod.smul_mk,mem_hSpace.mp k Z,sub_self] using s
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ((line_eq k z l).le q)
  refine top ((1+c^2) • x) ?_ (smul_ne_zero (by positivity) z)
  have d := U.sub_mem a (U.smul_mem c (j _ _ a))
  simpa only [Prod.smul_mk,Prod.mk_sub_mk,smul_neg,smul_smul,sub_self,sub_neg_eq_add,
    pow_two,add_smul,one_smul] using d

end QINilpotent.PaperII.Short
