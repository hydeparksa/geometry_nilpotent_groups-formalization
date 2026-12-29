module

public import QINilpotent.PaperII.Coercivity.Tests
public import QINilpotent.PaperII.Coercivity.Subspace

/-! Transfer the commutator bounds from the representation to the
horizontal space. Conjugating by the inverse leaves every test vector
in the fixed finite family. -/
@[expose] public section
namespace QINilpotent.PaperII.Coercivity
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Homology Detection Cartan
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {M : Subgroup (V ≃ₗ[ℝ] V)} {m : ℝ} {f g : (V ≃ₗ[ℝ] V) → ℝ}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {ρ : Rep (fullGroup H.horizontal) W} {v w : W} {ℓ : Dual ℝ W}
    {X Y : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)}
    (s : NormalBetween (fullGroup H.horizontal) M) (h : Witness ρ M v ℓ) (t : Tested H ρ)
    (m : ℝ)

include s h t

variable (p : PolarGroup (fullGroup H.horizontal))
include p

theorem factor_control (x : X ∈ factor ρ v) :
    Controlled H M m (fun a => ‖X - operator a⁻¹ * X * operator a‖^2) := by
  classical
  let U := factor ρ v
  let Y (a : V ≃ₗ[ℝ] V) := X - operator a⁻¹ * X * operator a
  have b (a) (ma : a ∈ M) : Y a ∈ U :=
    U.sub_mem x (h.factor_conj (closed_full H) (mem_operators.mpr
      ((fullGroup H.horizontal).inv_mem (s.upper ma))) (mem_operators.mpr (s.upper ma))
        (inv_op a) (op_inv a) x)
  let O := compactOrbit ρ (fullGroup H.horizontal) v
  let u (w : O) := (ContinuousLinearMap.apply ℝ W w.val).toLinearMap.comp ρ.d.toLinearMap
  have k (Z) (z : Z ∈ U) (hz : ∀ a, u a Z = 0) : Z = 0 :=
    h.faithful (closed_full H) p z (fun w m => hz ⟨w,m⟩)
  have f (w : O) : Controlled H M m (fun a => ‖u w (Y a)‖^2) :=
    difference_control s h t m (factor_le ρ v (closed_full H) x) w.property
  exact controlled_subspace U Y u b k f

theorem horizontal_control (x : X ∈ factor ρ v) :
    Controlled H M m (fun a => ‖br (operator a) X‖^2) := by
  apply ((factor_control s h t m p x).smul (sq_nonneg m)).mono
  intro a _ b
  have eq : br (operator a) X = operator a * (X - operator a⁻¹ * X * operator a) := by
    rw [mul_sub,← mul_assoc,← mul_assoc,op_inv,one_mul,br_eq]
  rw [eq,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right b.1 (norm_nonneg _))) 2

theorem projected_control {ι : Type*} [Fintype ι] (e : Basis ι ℝ V) :
    Controlled H M m (fun a => ‖Energy.normalPart e (matrices e (factor ρ v)) (operator a)‖^2) := by
  refine controlled_family operator (fun X : factor ρ v => br.flip X.val)
    (Energy.normalPart e (matrices e (factor ρ v))).toLinearMap ?_
    (fun X => horizontal_control s h t m p X.property)
  intro A d
  exact normal_zero e (T := factor ρ v) (A := A) (fun X x => sub_eq_zero.mp (d ⟨X,x⟩))

end QINilpotent.PaperII.Coercivity
