module

public import QINilpotent.PaperII.Path.Marked

/-! There are only three possible levels in the face. One
string in the direction of the path sum reaches all three. -/
@[expose] public section
namespace QINilpotent.PaperII.Path
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Edge

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}

theorem in_weights (w : Parabolic.Word G μ J ν x) (n : x ≠ 0) : ν ∈ Parabolic.weights μ J :=
  ⟨mem_weights.mpr ⟨_,w.weight,n⟩,w.loss⟩

theorem Marked.levels (p : Marked G D μ α J η) (w : Parabolic.Word G μ J ν x) (n : x ≠ 0) :
    ν (coroot η) = 2 ∨ ν (coroot η) = 0 ∨ ν (coroot η) = -2 := by
  induction w with
  | start => exact Or.inl p.height
  | @lower ν x β X w b l ih =>
    have e := ih (fun h => n (by rw [h,map_zero]))
    by_cases h : β = α
    · have r := p.bound (in_weights (w.lower b l) n)
      rw [LinearMap.sub_apply,h,p.shape.value] at r ⊢
      rcases e with u|u|u
      · right; left; linarith
      · right; right; linarith
      linarith
    rwa [LinearMap.sub_apply,p.shape.other b h,sub_zero]

theorem Marked.middle_weight (p : Marked G D μ α J η) : (μ - η) (coroot η) = 0 := by
  rw [LinearMap.sub_apply,p.height,coroot_value (ne_of_positive p.shape.root),sub_self]

theorem Marked.mirror (p : Marked G D μ α J η) :
    Strings.mirror η μ = μ - (η+η) := by
  rw [Strings.mirror,p.height,two_smul]

theorem Marked.string (p : Marked G D μ α J η) (u : UnitLowering G η X)
    (m : x ∈ hSpace T μ) (n : x ≠ 0) :
    X x ∈ hSpace T (μ-η) ∧ X x ≠ 0 ∧
      X (X x) ∈ hSpace T (μ-(η+η)) ∧ X (X x) ≠ 0 := by
  have a := p.shape.root
  have w : (coroot η).val x = (2 : ℝ) • x := by rw [mem_hSpace.mp m,p.height]
  have z := p.highest.kills (p.torus.adj_lowering p.closed p.polar
    (mem_lowering (by rw [LinearMap.neg_apply]; exact neg_lt_zero.mpr a.1) u.1)) m
  obtain ⟨k,e,b,_⟩ := u.length p.toChamber (ne_of_positive a) w z n
  have h : k = 2 := by exact_mod_cast e.symm
  rw [h,pow_two] at b
  have l : X (X x) ≠ 0 := b
  refine ⟨by rw [sub_eq_add_neg]; exact root_shift u.1 m,fun t => l (by rw [t,map_zero]),?_,l⟩
  rw [show μ - (η + η) = μ + -η + -η by abel]
  exact root_shift u.1 (root_shift u.1 m)

end QINilpotent.PaperII.Path
