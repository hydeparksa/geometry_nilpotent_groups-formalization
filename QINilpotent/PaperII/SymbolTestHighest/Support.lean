module

public import QINilpotent.PaperII.SymbolTestHighest.Line

/-! Every chain is a sum of homogeneous chains, and only finitely many
losses occur in a fixed exterior degree. -/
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
open NormedSpace
variable {X : V →L[ℝ] V}

def spectrum (H : Stratified e D i c) (μ : T →ₗ[ℝ] ℝ) (n : ℕ) :=
  {δ | ∃ j, ∃ C : Chain L n, Pure H μ j δ C ∧ C ≠ 0}

theorem finite_spectrum (H : Stratified e D i c) (μ : T →ₗ[ℝ] ℝ) (n : ℕ) :
    (spectrum H μ n).Finite := by
  let _ : AddCommGroup (Chain L n) := Module.addCommMonoidToAddCommGroup ℝ
  let b := Module.finBasis ℝ T
  let A (j) : End ℝ (Chain L n) := pushChain (toral H μ (b j)) n
  let P := fun j => {r : ℝ | (A j).HasEigenvalue r}
  let f (δ : T →ₗ[ℝ] ℝ) := fun j => Real.exp (-δ (b j))
  have hi : Function.Injective f := by
    intro x y e
    exact b.ext fun j => neg_injective (Real.exp_injective (congrFun e j))
  refine ((Set.Finite.pi (t := P) (fun j => (A j).finite_hasEigenvalue)).preimage hi.injOn).subset ?_
  rintro δ ⟨j,C,d,w⟩ k _
  exact (Submodule.ne_bot_iff _).mpr ⟨C,End.mem_eigenspace_iff.mpr (d.2 (b k)),w⟩

theorem pure_zero (H : Stratified e D i c) (μ : T →ₗ[ℝ] ℝ) (v : Fin 0 → L) :
    Pure H μ 0 0 (simple v) := by
  have t (A : L →L[ℝ] L) : pushChain A _ (simple v) = simple v := by
    have z : A ∘ v = v := funext fun j => j.elim0
    exact congrArg simple z
  constructor
  · intro r hr b
    rw [pow_zero,one_smul]
    exact DFunLike.congr_fun (t (D.linear e r)) b
  intro Z
  rw [t,LinearMap.zero_apply,neg_zero,Real.exp_zero,one_smul]

theorem pure_span (f : Frame H Y μ) (n : ℕ) :
    Submodule.span ℝ {C : Chain L n | ∃ j δ, Pure H μ j δ C} = ⊤ := by
  induction n with
  | zero =>
    apply top_unique
    rw [← part_top]
    exact part_le fun v _ => Submodule.subset_span ⟨_,_,pure_zero H μ v⟩
  | succ n ih =>
    let S := Submodule.span ℝ {C : Chain L (n+1) | ∃ j δ, Pure H μ j δ C}
    apply top_unique
    rw [← part_top]
    apply part_generate (U := range f.basis) f.basis.span_eq.ge
    rintro _ ⟨a,rfl⟩ C _
    suffices (⊤ : Submodule ℝ (Chain L n)) ≤ S.comap (insertAt n (f.basis a)) from
      this (Submodule.mem_top : C ∈ (⊤ : Submodule ℝ _))
    rw [← ih]
    refine Submodule.span_le.mpr ?_
    rintro B ⟨j,δ,t⟩
    exact Submodule.subset_span ⟨_,_,t.insert (f.letter a)⟩

theorem pure_induction (f : Frame H Y μ) {motive : Chain L n → Prop} (C : Chain L n)
    (base : ∀ j δ B, Pure H μ j δ B → motive B) (zero : motive 0)
    (add : ∀ A B, motive A → motive B → motive (A+B))
    (mul : ∀ (r : ℝ) A, motive A → motive (r • A)) : motive C := by
  have h : C ∈ Submodule.span ℝ {B : Chain L n | ∃ j δ, Pure H μ j δ B} := by
    rw [pure_span f]; trivial
  induction h using Submodule.span_induction with
  | zero => exact zero
  | add A B _ _ x y => exact add A B x y
  | smul r A _ m => exact mul r A m
  | mem B h => obtain ⟨j,δ,p⟩ := h; exact base j δ B p

end SymbolTest

end QINilpotent.PaperII
