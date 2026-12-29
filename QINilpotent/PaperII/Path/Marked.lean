module

public import QINilpotent.PaperII.Path.Shape

/-! With just one mark, of value one at the first node, the
path sum pairs to two with the highest weight. The extreme weights
for its coroot are unique. -/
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

structure Marked (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (μ α : T →ₗ[ℝ] ℝ)
    (J : Set (T →ₗ[ℝ] ℝ)) (η : T →ₗ[ℝ] ℝ) : Prop extends Generated G D μ where
  route : Route G D α J η
  line : multiplicity G α = 1
  label : μ (coroot α) = 1
  only : ∀ β ∈ J, β ∈ active G D μ → β = α
  top_line : finrank ℝ (hSpace T μ) = 1

theorem Marked.shape (p : Marked G D μ α J η) : Shape G D α J η :=
  p.route.shape p.toChamber

theorem Marked.height (p : Marked G D μ α J η) : μ (coroot η) = 2 := by
  have a := (p.route.nodes p.route.head).1
  have z (β) (b : β ∈ J) (n : β ≠ α) : β (sharp T μ) = 0 := by
    rw [sharp_symm]
    have q := p.nonneg p.highest (p.route.nodes b).1
    exact (q.eq_of_not_lt (fun s => n (p.only _ b ⟨(p.route.nodes b).1,s⟩))).symm
  have r := p.shape
  apply mul_right_cancel₀ (factor_pos (ne_of_positive r.root)).ne'
  rw [← Edge.evaluate (ne_of_positive r.root),sharp_symm,p.route.coefficient p.route.head z,
    sharp_symm,Edge.evaluate (ne_of_positive a),p.label,one_mul,(r.longer p.line).1]

theorem Marked.nonnegative (p : Marked G D μ α J η) : ∀ β ∈ J, 0 ≤ β (coroot η) := by
  intro β b
  by_cases n : β = α
  · rw [n,p.shape.value]; exact zero_le_two
  exact (p.shape.other b n).ge

theorem Marked.strict (p : Marked G D μ α J η) : ∀ β ∈ J, β ∈ active G D μ → 0 < β (coroot η) :=
  fun β b w => by rw [p.only β b w,p.shape.value]; exact zero_lt_two

theorem Marked.upper_weight (p : Marked G D μ α J η) (b : ν ∈ Parabolic.weights μ J)
    (w : ν (coroot η) = 2) : ν = μ :=
  p.unique_top p.route.nodes p.nonnegative p.strict b (w.trans p.height.symm)

theorem Marked.lower_weight (p : Marked G D μ α J η) (b : ν ∈ Parabolic.weights μ J)
    (w : ν (coroot η) = -2) : ν = mirror η μ :=
  p.unique_bottom p.route.nodes p.shape.root p.route.loss p.nonnegative p.strict b (by
    rw [w,p.height])

theorem Marked.bound (p : Marked G D μ α J η) (b : ν ∈ Parabolic.weights μ J) :
    -2 ≤ ν (coroot η) := by
  rw [← p.height]
  exact p.lower p.route.nodes p.shape.root p.route.loss p.nonnegative b

end QINilpotent.PaperII.Path
