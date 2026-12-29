module

public import QINilpotent.PaperII.GenericFrame.Injective

/-! Vanishing of the combined minors means that adjoining any column
of the second frame destroys injectivity. This is a closed relation
even at a rank drop. -/
@[expose] public section
namespace QINilpotent.PaperII.GenericFrame
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open LocalWeights OrbitForms
open MatrixGroup Variation Adapted Orbit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {J : Subgroup (V ≃ₗ[ℝ] V)} {A B : V →L[ℝ] V} {a : V ≃ₗ[ℝ] V}
    {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {L M : E →L[ℝ] V} {P : V →L[ℝ] W} {R S : Submodule ℝ V}

noncomputable def addColumn (L M : E →L[ℝ] V) (z : E) : E × ℝ →L[ℝ] V :=
  L.comp (ContinuousLinearMap.fst ℝ E ℝ) +
    (ContinuousLinearMap.snd ℝ E ℝ).smulRight (M z)

def Compatible (P : V →L[ℝ] W) (A : V →L[ℝ] V) (L M : E →L[ℝ] V) : Prop :=
  ∀ z, ¬ Function.Injective (P.comp (A.comp (addColumn L M z)))

def Related (J : Subgroup (V ≃ₗ[ℝ] V)) (P : V →L[ℝ] W) (L M : E →L[ℝ] V) : Prop :=
  ∀ A ∈ MatrixGroup.principal J, Compatible P A L M

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem compatible (h : Function.Injective (P.comp (A.comp L))) :
    Compatible P A L M ↔ ∀ z, ∃ y, P (A (L y)) = P (A (M z)) := by
  constructor
  · intro t z
    by_contra v
    apply t z
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨y,r⟩ e
    change P (A (L y + r • M z)) = 0 at e
    rw [map_add,map_smul,map_add,map_smul] at e
    by_cases q : r = 0
    · rw [q,zero_smul,add_zero] at e
      have u : y = 0 := h (e.trans (map_zero (P.comp (A.comp L))).symm)
      rw [u,q]
      rfl
    apply (v _).elim
    refine ⟨(-r⁻¹) • y,?_⟩
    rw [map_smul,map_smul,map_smul,eq_neg_of_add_eq_zero_left e,neg_smul,smul_neg,neg_neg,
      inv_smul_smul₀ q]
  intro t z m
  obtain ⟨y,e⟩ := t z
  have v : (y,(0:ℝ)) = (0,1) := by
    apply m
    change P (A (L y + (0:ℝ) • M z)) = P (A (L 0 + (1:ℝ) • M z))
    simpa using e
  exact zero_ne_one (congrArg Prod.snd v)

theorem decide_at (j : ClosedGroup J) (P : V →L[ℝ] W) (L M : E →L[ℝ] V) :
    ∀ᶠ A in generic J, Compatible P A L M ↔ Related J P L M := by
  by_cases t : Related J P L M
  · filter_upwards [mem j] with A a using iff_of_true (t A a) t
  have n := t
  simp only [Related,Compatible,not_forall,not_not,exists_prop] at n
  obtain ⟨A,a,z,p⟩ := n
  filter_upwards [injective j a p] with B b using iff_of_false (fun k => k z b) t

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ E] in
theorem add_cont (z : E) :
    Continuous (fun p : (E →L[ℝ] V) × (E →L[ℝ] V) => addColumn p.1 p.2 z) :=
  (continuous_fst.clm_comp continuous_const).add
    ((StrongDual.smulRightL ℝ (E × ℝ) V (ContinuousLinearMap.snd ℝ E ℝ)).continuous.comp
      (continuous_snd.clm_apply continuous_const))

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem closed {Y : Type*} [TopologicalSpace Y]
    {a : Y → V →L[ℝ] V} {l m : Y → E →L[ℝ] V} (P : V →L[ℝ] W)
    (b : Continuous a) (c : Continuous l) (d : Continuous m) :
    IsClosed {y | Compatible P (a y) (l y) (m y)} := by
  simp only [Compatible,ofPred_forall]
  refine isClosed_iInter fun z => ?_
  have t : Continuous (fun y => P.comp (a y |>.comp (addColumn (l y) (m y) z))) :=
    continuous_const.clm_comp (b.clm_comp ((add_cont z).comp (c.prodMk d)))
  exact (ContinuousLinearMap.isOpen_injective.preimage t).isClosed_compl

omit [FiniteDimensional ℝ W] in
theorem closed_related (J : Subgroup (V ≃ₗ[ℝ] V)) (P : V →L[ℝ] W) :
    IsClosed {p : (E →L[ℝ] V) × (E →L[ℝ] V) | Related J P p.1 p.2} := by
  simp only [Related,ofPred_forall]
  exact isClosed_iInter fun A => isClosed_iInter fun _ =>
    closed _ continuous_const continuous_fst continuous_snd

end QINilpotent.PaperII.GenericFrame
