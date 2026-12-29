module

public import QINilpotent.PaperII.SymbolLossWords.Abelian
public import QINilpotent.PaperII.Parabolic.Activity

/-! A word of simple loss has one lowered letter. This also shows that the corresponding simple root is marked. -/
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
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {r s : M} {w : M →ₗ[ℝ] ℂ} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}
    {R : Cohomology H 1 q M} {d : Line Y μ}
    {X U : V →L[ℝ] V} {B₂ : Chain L 2}
    {C₁ : Chain L 1} {C₃ : Chain L 3}
    {ξ : L →L[ℝ] ℝ}
variable (g : Generated (fullGroup H.horizontal) Y μ)

include g

theorem single_letter (a : RootWord H Y μ ν v) (s : μ-ν ∈ nodes (fullGroup H.horizontal) Y)
    (u : v ≠ 0) : μ-ν ∈ Span.active (fullGroup H.horizontal) Y μ := by
  cases a with
  | start =>
    have t := ne_of_positive s.1
    exact (t (sub_self _)).elim
  | @lower ν v α X b m x =>
    have l : μ-(ν-α) = (μ-ν)+α := by abel
    rw [l] at s
    have d := split_loss g (Word.loss b)
      (show α ∈ cone H Y from AddSubmonoid.subset_closure m) (Or.inr s)
    have z := d.resolve_right (ne_of_positive m.1)
    rw [l,z,zero_add]
    exact of_not_not fun h => u (g.kill g.highest m.1 h x ((sub_eq_zero.mp z).symm ▸ b.weight))

theorem Atom.simple (d : Line Y μ) (b : Atom H Y μ j δ x)
    (s : δ ∈ nodes (fullGroup H.horizontal) Y) (u : x ≠ 0) :
    δ ∈ Span.active (fullGroup H.horizontal) Y μ ∧
    ∃ v ∈ hSpace T (μ-δ), x = shift H d j (i v) := by
  induction b with
  | @start ν v a =>
    have z : v ≠ 0 := fun p => u (by rw [p,map_zero])
    exact ⟨single_letter g a s z,v,by rw [sub_sub_cancel]; exact a.weight,rfl⟩
  | @next ν v j κ y a b ih =>
    rcases split_loss g (Word.loss a) b.loss (Or.inr s) with e|e
    · have z : y ≠ 0 := fun p => u (by rw [p,map_zero])
      have m : v ∈ hSpace T μ := (sub_eq_zero.mp e).symm ▸ a.weight
      rw [e,zero_add] at s ⊢
      obtain ⟨t,w,l,rfl⟩ := ih s z
      refine ⟨t,d.α v • w,Submodule.smul_mem _ _ l,?_⟩
      conv => lhs; rw [← d.scalar m,map_smul i,map_smul,smul_apply]
      rw [map_smul,map_smul,shift_succ]
    rw [e,add_zero] at s ⊢
    have n : v ≠ 0 := fun p => u (by rw [p,map_zero,map_zero]; rfl)
    rcases b.zero g d e with l|⟨rfl,z,l⟩
    · exact (u (by rw [l,map_zero])).elim
    refine ⟨single_letter g a s n,(-z) • v,?_,?_⟩
    · rw [sub_sub_cancel]
      exact Submodule.smul_mem _ _ a.weight
    rw [l,map_smul,ExpChart.ad_skew H.smooth,map_smul,map_smul,shift_succ,shift_zero,
      smul_neg,neg_smul]

theorem simple_span (d : Line Y μ) (s : δ ∈ nodes (fullGroup H.horizontal) Y)
    (b : Pure H μ q δ B₂) (E : Submodule ℝ (Chain L 2))
    (h : δ ∈ Span.active (fullGroup H.horizontal) Y μ → ∀ j, q = j+2 →
      ∀ v ∈ hSpace T (μ-δ), pair (i d.x) (shift H d j (i v)) ∈ E) : B₂ ∈ E := by
  have p {j k : ℕ} {u v : L} {κ ν : T →ₗ[ℝ] ℝ} (a : Atom H Y μ j κ u) (l : Atom H Y μ k ν v)
      (w : q = j+1+(k+1)) (e : δ = κ+ν) (z : κ = 0) : pair u v ∈ E := by
    rcases a.zero g d z with rfl|⟨rfl,t,rfl⟩
    · rw [map_zero,LinearMap.zero_apply]
      exact E.zero_mem
    rw [z,zero_add] at e
    subst ν
    by_cases v0 : v = 0
    · rw [v0,map_zero]
      exact E.zero_mem
    obtain ⟨m,y,u,rfl⟩ := l.simple g d s v0
    rw [map_smul,LinearMap.smul_apply]
    exact E.smul_mem _ (h m k (by omega) y u)
  refine atom_two g b E ?_
  intro j κ u k ν v a l w e
  rcases split_loss g a.loss l.loss (Or.inr (e ▸ s)) with x|x
  · exact p a l w e x
  rw [pair_swap]
  exact E.smul_mem _ (p l a (by omega) (by rwa [add_comm]) x)

end SymbolLoss

end QINilpotent.PaperII
