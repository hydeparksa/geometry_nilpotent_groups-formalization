module

public import QINilpotent.PaperII.ShortCubic.Lift
public import QINilpotent.PaperII.ShortVector.Four

/-! Transport to the off-diagonal model identifies the second Carnot stratum with the full exterior square. The argument works over the reals, including the four-dimensional Lorentz module. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering RankOne
open WallVolume WallSpectrum

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B : L →L[ℝ] L} {n j k : ℕ} {u v : L} {θ t : ℝ}
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {I : Type} [DecidableEq I] [Fintype I] {s : OrthogonalModel.Signs ℝ I} {t₀ i₀ : I}
open OrthogonalModel LightFrame SymbolLoss
attribute [local instance 100] LieRing.ofAssociativeRing

variable (p : Plane s t₀ i₀ U) (d : Data (fullGroup H.horizontal) Y α U)
    (h : Summit (fullGroup H.horizontal) Y μ x) (q : Descent.{0} H Y μ)

namespace Vector

noncomputable def form (τ : Form V 2) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ where
  toFun x := (Relation.slot τ x).toLinearMap
  map_add' x y := by
    ext z
    change Relation.slot τ (x+y) z = Relation.slot τ x z + Relation.slot τ y z
    simp only [Relation.slot_apply,Relation.swap τ z]
    rw [← Relation.slot_apply,map_add,neg_add,Relation.slot_apply,Relation.slot_apply]
  map_smul' t x := by
    ext z
    change Relation.slot τ (t • x) z = t • Relation.slot τ x z
    simp only [Relation.slot_apply,Relation.swap τ z]
    rw [← Relation.slot_apply,map_smul,smul_neg,Relation.slot_apply]

omit [FiniteDimensional ℝ V] in
theorem form_apply (τ : Form V 2) (x y : V) : form τ x y = τ ![x,y] :=
  Relation.slot_apply τ x y

include p d h in
theorem full (w : μ (coroot α) = 2)
    (n : ∃ a b c, H.tensor.T a b c ≠ 0) : SymbolLoss.Full H := by
  let _ := ExpChart.lieRing H.smooth
  let _ := ExpChart.lieAlgebra H.smooth
  let A := p.vector.equiv d h w
  let θ := p.vector.input d h w
  have eq (a : V) : θ (A a) = i a := p.vector.input_eq d h w _ _ rfl
  have t : ∃ a b, ⁅θ a,θ b⁆ ≠ 0 := by
    obtain ⟨a,b,c,g⟩ := n
    refine ⟨A b,A c,?_⟩
    rw [eq,eq]
    intro l
    apply g
    change e.ad (i a) ⁅i b,i c⁆ = 0
    rw [l,map_zero]
  intro τ
  let B := (form τ).compl₁₂ A.symm.toLinearMap A.symm.toLinearMap
  have z (a b) : B a b = τ ![A.symm a,A.symm b] := form_apply τ _ _
  obtain ⟨l,m⟩ := lift p.dimension p.signature (p.vector.compatible d h w) t B
    (fun a b => by rw [z,z,Relation.swap τ (A.symm a)])
  refine ⟨l,fun v u => ?_⟩
  have r := m (A v) (A u)
  rw [eq,eq,z,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply] at r
  exact r

end Vector

end QINilpotent.PaperII.Short
