module

public import QINilpotent.PaperII.Homology.Pairing

/-! Homology coefficients are exactly equal-weight minors on the
graded automorphism group. Both directions are needed in red:test. -/
@[expose] public section
namespace QINilpotent.PaperII.Homology
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Cartan
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L}

def Coefficient (H : Stratified e D i c) (ρ : Rep (fullGroup H.horizontal) W)
    (w : W) (ℓ : Dual ℝ W) (P : (L →L[ℝ] L) → ℝ) : Prop :=
  ∀ ⦃a A⦄, Realises H a A → P A = ℓ (ρ.act (operator a) w)

def Tested (H : Stratified e D i c) (ρ : Rep (fullGroup H.horizontal) W) : Prop :=
  ∀ w ℓ, ∃ P, HomologyTest e D P ∧ Coefficient H ρ w ℓ P

theorem tested (p : PolarGroup (fullGroup H.horizontal)) (h : Words e i c σ q)
    (n j : ℕ) : Tested H (representation p h n j) := by
  intro w ℓ
  obtain ⟨α,ha,f⟩ := dual_form ℓ
  have hw : chain q (n+1) w.val ∈ cycles e D n j := w.property.1
  refine ⟨_,HomologyTest.coeff hw.1 ha.1 hw.2 ha.2,?_⟩
  intro a A m
  rw [f,class_action p h m,push_apply]
  rfl

theorem coefficient (p : PolarGroup (fullGroup H.horizontal)) (h : Words e i c σ q)
    {C : Chain L (n+1)} {α : Form L (n+1)} (hc : C ∈ cycles e D n j)
    (ha : α ∈ cocycles H (n+1) j) :
    ∃ w ℓ, Coefficient H (representation p h n j) w ℓ (minor C α) := by
  obtain ⟨v,hv⟩ := representative H (h.surjective H) hc
  refine ⟨v,(evaluate H q n j).flip ⟨α,ha⟩,?_⟩
  intro a A m
  change C (α.compContinuousLinearMap A) =
    chain q (n+1) ((representation p h n j).act (operator a) v).val α
  rw [class_action p h m,push_apply]
  exact sub_eq_zero.mp (annihilates hv (closed_pull m ha.1) (weight_pull m ha.2))

omit [FiniteDimensional ℝ V] in
theorem identity (H : Stratified e D i c) : Realises H 1 1 :=
  ⟨MulEquiv.refl G,⟨⟨continuous_id,continuous_id,fun _ _ _ => rfl⟩,fun _ => rfl⟩,fun _ => rfl⟩

theorem Coefficient.one {ρ : Rep (fullGroup H.horizontal) W} {w : W} {ℓ : Dual ℝ W}
    {P : (L →L[ℝ] L) → ℝ} (f : Coefficient H ρ w ℓ P) : P 1 = ℓ w := by
  rw [f (identity H),op_one,ρ.one]
  rfl

end QINilpotent.PaperII.Homology
