module

public import QINilpotent.PaperII.SymbolLossSpectral.Separate

/-! The bidegree projector is used both on ideals of chains and on spans of bracket words. -/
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

theorem filters (H : Stratified e D i c) (μ : T →ₗ[ℝ] ℝ) (n j : ℕ) (δ : T →ₗ[ℝ] ℝ)
    (s : Set (ℕ × (T →ₗ[ℝ] ℝ))) (h : s.Finite) :
    ∃ J : End ℝ (Chain L n), Preserved H μ J ∧ (∀ B, Pure H μ j δ B → J B = B) ∧
      ∀ k κ, (k,κ) ∈ s → (j,δ) ≠ (k,κ) → ∀ B, Pure H μ k κ B → J B = 0 := by
  induction s, h using Set.Finite.induction_on with
  | empty => exact ⟨LinearMap.id,fun _ _ _ a => a,fun _ _ => rfl,fun _ _ u => u.elim⟩
  | @insert a s _ _ ih =>
    obtain ⟨m,θ⟩ := a
    obtain ⟨J,t,h,u⟩ := ih
    by_cases b : (j,δ) = (m,θ)
    · refine ⟨J,t,h,?_⟩
      intro k κ p v B z
      rcases Set.mem_insert_iff.mp p with e|e
      · exact (v (b.trans e.symm)).elim
      exact u k κ e v _ z
    obtain ⟨I,w,l,f,d⟩ := separate H μ n b
    refine ⟨J.comp I,fun S h B a => t _ h _ (w _ h _ a),?_,?_⟩
    · intro B z
      rw [LinearMap.comp_apply,l _ z,h _ z]
    intro k κ p v B z
    rw [LinearMap.comp_apply]
    rcases Set.mem_insert_iff.mp p with e|e
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rw [f _ z,map_zero]
    obtain ⟨r,u'⟩ := d _ _ _ z
    rw [u',map_smul,u _ _ e v _ z,smul_zero]

structure Selector (H : Stratified e D i c) (μ : T →ₗ[ℝ] ℝ) (n j : ℕ) (δ : T →ₗ[ℝ] ℝ) where
  J : End ℝ (Chain L n)
  preserves : Preserved H μ J
  on : ∀ B, Pure H μ j δ B → J B = B
  off : ∀ ⦃k κ⦄, (j,δ) ≠ (k,κ) → ∀ B, Pure H μ k κ B → J B = 0

theorem select (H : Stratified e D i c) (μ : T →ₗ[ℝ] ℝ) (n j : ℕ) (δ : T →ₗ[ℝ] ℝ) :
    Nonempty (Selector H μ n j δ) := by
  obtain ⟨J,t,h,u⟩ := filters H μ n j δ _
    ((Set.finite_Iic (n*(c+1))).prod (finite_spectrum H μ n))
  refine ⟨J,t,h,fun k κ e B b => ?_⟩
  by_cases z : B = 0
  · rw [z,map_zero]
  exact u k κ ⟨degree_bound H b.1 z,k,B,b,z⟩ e B b

theorem Selector.pure (p : Selector H μ n j δ) (f : Frame H Y μ) (B : Chain L n) :
    Pure H μ j δ (p.J B) := by
  let S := chains H μ δ j n
  change p.J B ∈ S
  induction B using pure_induction f with
  | zero => rw [map_zero]; exact S.zero_mem
  | add A B h k => rw [map_add]; exact S.add_mem h k
  | mul t B h => rw [map_smul]; exact S.smul_mem t h
  | base k κ B b =>
    by_cases e : (j,δ) = (k,κ)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rw [p.on _ b]
      exact b
    rw [p.off e _ b]
    exact S.zero_mem

theorem homogeneous_span (t : Pure H μ j δ C) (E : Submodule ℝ (Chain L n))
    (B : Set (Chain L n)) (b : Submodule.span ℝ B = ⊤)
    (all : ∀ C ∈ B, ∃ k κ, Pure H μ k κ C ∧ ((j,δ) = (k,κ) → C ∈ E)) : C ∈ E := by
  obtain ⟨p⟩ := select H μ n j δ
  have e : Submodule.span ℝ B ≤ E.comap p.J := by
    refine Submodule.span_le.mpr ?_
    intro z h
    obtain ⟨k,κ,m,u⟩ := all z h
    change p.J z ∈ E
    by_cases d : (j,δ) = (k,κ)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj d
      rw [p.on _ m]
      exact u rfl
    rw [p.off d _ m]
    exact E.zero_mem
  rw [b] at e
  rw [← p.on _ t]
  exact e Submodule.mem_top

end SymbolLoss

end QINilpotent.PaperII
