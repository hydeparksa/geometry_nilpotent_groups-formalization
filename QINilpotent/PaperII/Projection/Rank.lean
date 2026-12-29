module

public import QINilpotent.PaperII.PowerSum.Horizontal

/-! A nonzero real parameter acts by a similarity. If two
scalar real forms vanished on a common nonzero vector, both
parts of a putative rank-one complex operator would vanish. -/
@[expose] public section
namespace QINilpotent.PaperII.Projection
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible
open QINilpotent.PaperII.Fibres ChartPolynomial FiniteType
open QINilpotent.PaperII.Moments
open PlaneCR
open PowerSum Complex Graph
open scoped RealInnerProductSpace

variable {V E Z : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup Z] [Module ℝ Z]
    {X : Z →ₗ[ℝ] V →ₗ[ℝ] E} {x y : V} {T : ℂ →L[ℝ] V}

def Scaled (X : Z →ₗ[ℝ] V →ₗ[ℝ] E) : Prop :=
  ∀ z, z ≠ 0 → ∃ d : ℝ, 0 < d ∧ ∀ x, ‖X z x‖ ^ 2 = d * ‖x‖ ^ 2

theorem Scaled.cancel (h : Scaled X) (n : x ≠ 0) {z : Z} (e : X z x = 0) : z = 0 := by
  by_contra v
  obtain ⟨d,a,b⟩ := h z v
  have t := b x
  rw [e,norm_zero,zero_pow (by decide : 2 ≠ 0)] at t
  exact (mul_pos a (sq_pos_of_pos (norm_pos_iff.mpr n))).ne t

theorem Scaled.injective [Nontrivial V] (h : Scaled X) : Function.Injective X := by
  obtain ⟨x,n⟩ := exists_ne (0 : V)
  intro z w e
  apply sub_eq_zero.mp
  apply h.cancel n
  rw [map_sub,e,sub_self,LinearMap.zero_apply]

theorem Scaled.rank [FiniteDimensional ℝ V] (h : Scaled X) (d : 3 ≤ finrank ℝ V) :
    NoRankOne X := by
  intro l r u t z b p q
  have k : finrank ℝ (ℝ × ℝ) < finrank ℝ V := by
    rw [finrank_prod,finrank_self]
    exact d
  obtain ⟨x,m,n⟩ := (LinearMap.ker (l.prod r)).ne_bot_iff.mp
    (LinearMap.ker_ne_bot_of_finrank_lt k)
  have w : (l x,r x) = (0,0) := m
  obtain ⟨i,j⟩ := Prod.mk.inj w
  have a : z = 0 := h.cancel n (by rw [p,i,j,zero_smul,zero_smul,sub_zero])
  have c : b = 0 := h.cancel n (by rw [q,i,j,zero_smul,zero_smul,add_zero])
  by_cases f : ∀ y, l y = 0 ∧ r y = 0
  · exact Or.inl ⟨LinearMap.ext fun y => (f y).1,LinearMap.ext fun y => (f y).2⟩
  obtain ⟨y,e⟩ := not_forall.mp f
  exact Or.inr (Separation.complex_zero e (by rw [← p,a,map_zero,LinearMap.zero_apply])
    (by rw [← q,c,map_zero,LinearMap.zero_apply]))

end QINilpotent.PaperII.Projection
