module

public import QINilpotent.PaperII.Orbit.Spanning

/-! Commuting with the neutral skew action implies commuting with
every compression of the identity component. -/
@[expose] public section
namespace QINilpotent.PaperII.Orbit
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {E F W : Submodule ℝ V}
    {J L : E →L[ℝ] E} {M N : cyclic G E →L[ℝ] cyclic G E}

open NormedSpace

theorem compress_pow (h : X ∈ preserving E) (n : ℕ) :
    compress E E (X^n) = (compress E E X)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,compress_one]
  | succ n ih => rw [pow_succ,pow_succ,compress_mul _ h,ih]

theorem commute_compress_exp (h : X ∈ preserving E) (j : Commute J (compress E E X)) :
    Commute J (compress E E (exp X)) := by
  let m := (br J).comp (compress E E)
  have e : exp X ∈ LinearMap.ker m := by
    apply series_mem (exp_series_hasSum_exp' (𝕂 := ℝ) X)
    intro n
    apply Submodule.smul_mem
    rw [LinearMap.mem_ker,show m (X^n) = br J (compress E E (X^n)) from rfl,compress_pow h,br_eq]
    exact sub_eq_zero.mpr (j.pow_right n).eq
  exact sub_eq_zero.mp (show J * compress E E (exp X) - compress E E (exp X) * J = 0 from e)

def Centralises (G : Subgroup (V ≃ₗ[ℝ] V)) (T : Submodule ℝ (V →L[ℝ] V)) (J : E →L[ℝ] E) :=
  ∀ X ∈ skewCentraliser G T, Commute J (compress E E X)

theorem Centralises.mul (j : Centralises G T J) (l : Centralises G T L) : Centralises G T (J*L) :=
  fun X x => (j X x).mul_left (l X x)

theorem Centralises.adjoint (j : Centralises G T J) (hg : ClosedGroup G) :
    Centralises G T (J†) := by
  intro X x
  have e : X† = -X := (hg.skew_iff.mp x.2).2
  have m : X† ∈ skewCentraliser G T := by rw [e]; exact Submodule.neg_mem _ x
  have a : Commute (J†) ((compress E E (X†))†) := (j _ m).star_star
  rwa [compress_adj,ContinuousLinearMap.adjoint_adjoint] at a

theorem Centralises.compression {J : hSpace T μ →L[ℝ] hSpace T μ}
    (j : Centralises G T J) (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (r : Regular G D) (u : Highest G D μ) (a : A ∈ principal G) :
    Commute J (compress (hSpace T μ) (hSpace T μ) A) := by
  have le : middleSpan G T (hSpace T μ) ≤ LinearMap.ker (br J) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨Y,y,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,br_eq]
    exact sub_eq_zero.mpr (commute_compress_exp (preserves_neutral y.1) (j Y y)).eq
  have b := LinearMap.mem_ker.mp (le (red_compression t hg p r u a))
  rw [br_eq] at b
  exact sub_eq_zero.mp b

end QINilpotent.PaperII.Orbit
