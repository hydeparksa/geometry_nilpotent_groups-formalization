module

public import QINilpotent.PaperII.SymbolTestLiouville.Constancy

/-! Projection onto the highest real line and its dual character. The
transpose twist identifies highest covectors with highest vectors. -/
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

structure Line (Y : T) (μ : T →ₗ[ℝ] ℝ) where
  x : V
  α : V →L[ℝ] ℝ
  top : x ∈ hSpace T μ
  unit : α x = 1
  proj : ∀ v, ((hSpace T μ).orthogonalProjectionOnto v).val = α v • x

variable (g : Generated (fullGroup H.horizontal) Y μ)

theorem line (t : μ ∈ hWeights T) (r : finrank ℝ (hSpace T μ) = 1) :
    Nonempty (Line Y μ) := by
  obtain ⟨v,m,n⟩ := mem_weights.mp t
  let x : hSpace T μ := ⟨v,m⟩
  have nx : x ≠ 0 := fun p => n (congrArg Subtype.val p)
  obtain ⟨φ,o⟩ := Projective.exists_dual_eq_one ℝ nx
  let P := (hSpace T μ).orthogonalProjectionOnto
  refine ⟨v,φ.toContinuousLinearMap.comp P,m,?_,?_⟩
  · have eq : P v = x := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x
    change φ (P v) = 1
    rwa [eq]
  · intro y
    obtain ⟨s,w⟩ := exists_smul_eq_of_finrank_eq_one r nx (P y)
    change (P y).val = φ (P y) • v
    rw [← w,map_smul,o,smul_eq_mul,mul_one]
    rfl

namespace Line
variable (d : Line Y μ)

theorem ne : d.x ≠ 0 := fun p => one_ne_zero (d.unit.symm.trans (by rw [p,map_zero]))

theorem scalar (m : v ∈ hSpace T μ) : d.α v • d.x = v := by
  rw [← d.proj]
  exact congrArg Subtype.val
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨v,m⟩ : hSpace T μ))

noncomputable def axis : V →ₗ[ℝ] ℂ := Complex.ofRealCLM.toLinearMap.comp d.α.toLinearMap

theorem axis_apply (v : V) : d.axis v = d.α v := rfl

theorem axis_unit : d.axis d.x = 1 := by rw [axis_apply,d.unit,Complex.ofReal_one]

include g

theorem fixed (h : X ∈ lowering (fullGroup H.horizontal) Y) (v : V) :
    d.α (exp X v) = d.α v := by
  apply smul_left_injective ℝ d.ne
  dsimp only
  rw [← d.proj,← d.proj]
  congr 1
  apply ext_inner_right ℝ
  intro w
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    ← ContinuousLinearMap.adjoint_inner_right,g.highest.lower_fixed g.torus g.closed g.polar h
      w.property]

theorem limit (v : V) : Tendsto (fun t : ℝ => normal μ (t • Y) v) atTop (𝓝 (d.α v • d.x)) := by
  have p := cyclic_converges g.torus g.closed g.polar g.regular g.highest
    (show v ∈ Orbit.cyclic (fullGroup H.horizontal) (hSpace T μ) by rw [g.spans]; trivial)
  rw [← d.proj]
  simpa only [normal,smul_apply,map_smul,Real.exp_neg,smul_eq_mul,Submodule.coe_smul_of_tower,
    flow,one_smul] using (show Tendsto (fun s => (Real.exp (s * μ Y))⁻¹ • flow Y.val s v)
      atTop (𝓝 ((hSpace T μ).orthogonalProjectionOnto v).val) from p)

end Line

end SymbolTest

end QINilpotent.PaperII
