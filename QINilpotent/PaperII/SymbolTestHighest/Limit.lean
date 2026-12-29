module

public import QINilpotent.PaperII.SymbolTestHighest.Normalise

/-! Taking two limits in the projective character equations first selects the top horizontal line, then a single loss. -/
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
variable {f : Frame H Y μ} {w : Chain L n →ₗ[ℝ] ℂ}
    {ξ : V →ₗ[ℝ] ℂ} {U : Chain L n →ₗ[ℝ] Bundle H} {m : ℝ}
variable (g : Generated (fullGroup H.horizontal) Y μ) (d : Line Y μ)

include g in
theorem Line.torus (Z : T) (v : V) : d.axis (normal μ Z v) = d.axis v := by
  suffices d.α (normal μ Z v) = d.α v by rw [axis_apply,this,axis_apply]
  apply smul_left_injective ℝ d.ne
  dsimp only
  rw [← d.proj,← d.proj]
  congr 1
  apply ext_inner_right ℝ
  intro w
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    ← ContinuousLinearMap.adjoint_inner_right]
  have e : ((normal μ Z)†) w.val = w.val := by
    rw [normal,map_smul,adj_flow,g.torus.sym Z.property,smul_apply,
      flow_eigen (mem_hSpace.mp w.property Z),smul_smul,← Real.exp_add,one_mul,
      neg_add_cancel,Real.exp_zero,one_smul]
  rw [e]

def MinimalLoss (H : Stratified e D i c) (d : Line Y μ)
    (U : Chain L n →ₗ[ℝ] Bundle H) (δ : T →ₗ[ℝ] ℝ) :=
  ∀ κ ∈ Candidates H d U, δ Y ≤ κ Y

variable {d} {g}

theorem first_limit (g : Generated (fullGroup H.horizontal) Y μ)
    (cov : Covariant H U) (s : Character ((act H).comp i) U ξ w)
    (t : ξ d.x = 1) (p : δ ∈ supported H μ w) (a : MinimalLoss H d U δ) (f : Frame H Y μ) :
    ∃ b, Character ((act H).comp i) U d.axis b ∧ b ≠ 0 ∧
      ∀ κ ∈ supported H μ b, MinimalLoss H d U κ := by
  have bound : Bound H μ w Y (δ Y) := fun j κ C r m => a κ ⟨_,_,s,t,j,C,r,m⟩
  obtain ⟨b,h,e⟩ := weight_limit f bound
  refine ⟨b,Character.limit (zoom_character g cov s Y (δ Y)) ?_ h,?_,?_⟩
  · intro v
    have q := (ξ.continuous_of_finiteDimensional.tendsto _).comp (d.limit g v)
    rwa [map_smul,t,Complex.real_smul, mul_one] at q
  · obtain ⟨j,C,k,z⟩ := p
    intro m
    have r := e k
    rw [ite_eq_left rfl,m,LinearMap.zero_apply] at r
    exact z r.symm
  · rintro κ ⟨j,C,k,z⟩
    rw [e k] at z
    by_cases o : δ Y = κ Y
    · exact fun θ b => o ▸ a θ b
    rw [ite_eq_right o] at z
    exact (z rfl).elim

def Single (H : Stratified e D i c) (μ δ : T →ₗ[ℝ] ℝ) (w : Chain L n →ₗ[ℝ] ℂ) :=
  ∀ ⦃j κ B⦄, Pure H μ j κ B → w B ≠ 0 → κ = δ

theorem second_limit (g : Generated (fullGroup H.horizontal) Y μ)
    (cov : Covariant H U) (s : Character ((act H).comp i) U d.axis w)
    (z : w ≠ 0) (p : ∀ κ ∈ supported H μ w, MinimalLoss H d U κ) (f : Frame H Y μ) :
    ∃ δ b, Character ((act H).comp i) U d.axis b ∧ b ≠ 0 ∧
      Single H μ δ b ∧ MinimalLoss H d U δ := by
  have k := finite_spectrum H μ n
  obtain ⟨Z,_,sep⟩ := g.torus.generic g.closed k
  obtain ⟨δ,m,a⟩ := (k.subset (supported_le (w := w))).exists_minimalFor
    (fun κ => κ Z) _ (supported_nonempty f z)
  have bound : Bound H μ w Z (δ Z) :=
    fun j κ C r l => le_of_not_gt fun h => h.not_ge (a ⟨j,C,r,l⟩ h.le)
  obtain ⟨b,h,e⟩ := weight_limit f bound
  refine ⟨δ,b,Character.limit (zoom_character g cov s Z (δ Z)) ?_ h,?_,?_,p _ m⟩
  · intro v
    simp only [LinearMap.comp_apply,ContinuousLinearMap.coe_coe,d.torus g]
    exact tendsto_const_nhds
  · obtain ⟨j,C,u,z⟩ := m
    intro l
    have r := e u
    rw [ite_eq_left rfl,l,LinearMap.zero_apply] at r
    exact z r.symm
  · intro j κ B u z
    apply sep (Or.inr (supported_le (w := b) ⟨j,B,u,z⟩)) (Or.inr (supported_le m))
    rw [e u] at z
    by_contra v
    rw [ite_eq_right (Ne.symm v)] at z
    exact z rfl

end SymbolTest

end QINilpotent.PaperII
