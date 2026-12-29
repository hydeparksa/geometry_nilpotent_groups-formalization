module

public import QINilpotent.PaperII.DoubleWall.Commutant

/-! Paper II §12. In the exceptional dimensions the skew
centraliser vanishes and an orthogonal element of the
centraliser is a sign. -/
@[expose] public section
namespace QINilpotent.PaperII.DoubleWall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Edge

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
variable {C W : V →L[ℝ] V}
variable (d : Pair G D α) (R : Module.End ℝ (rootSpace G T (-α)))
    (comm : ∀ {Z : V →L[ℝ] V} (z : Z ∈ rootSpace G T (-(α+α))), Commute R (spin d z))
include comm

theorem Pair.skew_centraliser (h : 3 < multiplicity G (α+α))
    (s : ∀ X, dot α (R X).val X.val = 0) : R = 0 := by
  obtain ⟨X,u⟩ := unit_exists d.short
  obtain ⟨r,e⟩ := d.scalar_commutant R comm h
  have t := s ⟨X,u.1⟩
  rw [e] at t
  change dot α (r • X) X = 0 at t
  rw [map_smul (dot α),LinearMap.smul_apply,smul_eq_mul,u.2,mul_one] at t
  rw [e,t,zero_smul]

theorem Pair.orthogonal_centraliser (h : 3 < multiplicity G (α+α))
    (s : ∀ X, dot α (R X).val (R X).val = dot α X.val X.val) :
    R = LinearMap.id ∨ R = -LinearMap.id := by
  obtain ⟨X,u⟩ := unit_exists d.short
  obtain ⟨r,e⟩ := d.scalar_commutant R comm h
  have t := s ⟨X,u.1⟩
  rw [e] at t
  change dot α (r • X) (r • X) = dot α X X at t
  rw [map_smul (dot α),LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
    u.2,mul_one,← sq] at t
  rcases sq_eq_one_iff.mp t with p | p
  · exact .inl (by rw [e,p,one_smul])
  · right
    rw [e,p]
    exact neg_one_smul ℝ (LinearMap.id : Module.End ℝ (rootSpace G T (-α)))

end QINilpotent.PaperII.DoubleWall
