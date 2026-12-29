module

public import QINilpotent.PaperII.SymbolComplexCoordinates.Obtuse

/-! Independence of the simple roots by taking absolute values in the Gram form. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k r q : ℕ}
    {x y : L} {u v : V} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {X Y : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}
namespace ChamberC
variable {β γ : ι → ℝ} {Z' : Vec (V →L[ℝ] V)}
    (p : PolarGroup (fullGroup H.horizontal)) (h : K.Hermitian)

noncomputable def normalSum (K : ChamberC H ι) (c : K.Node → ℝ) :=
  ∑ i, (c i : ℂ) • normal i

theorem normalSum_value (r : K.Node → ℝ) (i : ι) :
    (hilbert V).h (K.axis i) (K.normalSum r) = ((∑ b, r b • b.val) i : ℂ) := by
  simp only [normalSum,map_sum,map_smul,normal_value,smul_eq_mul,Finset.sum_apply,
    Pi.smul_apply,Complex.ofReal_sum,Complex.ofReal_mul]

theorem normalSum_pair (r : K.Node → ℝ) (Z : Vec (V →L[ℝ] V)) :
    ((hilbert V).h Z (K.normalSum r)).re =
      ∑ i, r i * ((hilbert V).h (normal i) Z).re := by
  simp only [normalSum,map_sum,map_smul,smul_eq_mul,Complex.re_sum,Complex.re_ofReal_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [← (hilbert V).h_sym Z,Complex.conj_re]

theorem normalSum_norm (r : K.Node → ℝ) :
    norm2 (K.normalSum r) =
      ∑ i, ∑ j, (r i * r j) * ((hilbert V).h (normal j) (normal i)).re := by
  simp only [norm2,normalSum_pair,Finset.mul_sum,mul_assoc]

include p h

theorem normalSum_zero (r : K.Node → ℝ) (d : ∑ i, r i • i.val = 0) : K.normalSum r = 0 := by
  have t : K.normalSum r ∈ K.cartan :=
    Submodule.sum_mem _ (fun b _ => Submodule.smul_mem _ _ (normal_mem p h b))
  exact cartan_ext t (zero_mem _) fun i => by
    rw [normalSum_value,d,Pi.zero_apply,Complex.ofReal_zero,map_zero]

theorem normalSum_bound (r : K.Node → ℝ) :
    norm2 (K.normalSum (fun i => |r i|)) ≤ norm2 (K.normalSum r) := by
  rw [normalSum_norm,normalSum_norm]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases z : j = i
  · subst j
    rw [abs_mul_abs_self]
  rw [← abs_mul]
  exact mul_le_mul_of_nonpos_right (le_abs_self _) (normal_off p h j i z)

theorem simple_independent : LinearIndependent ℝ (fun i : K.Node => i.val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro r t i
  by_contra n
  have u := normalSum_bound p h r
  rw [normalSum_zero p h r t,show norm2 (0 : Vec (V →L[ℝ] V)) = ((hilbert V).h 0 0).re from rfl,RealPair.h_zero,LinearMap.zero_apply] at u
  refine ((hilbert V).h_pos ?_).not_ge u
  intro z
  have w := normalSum_value (fun j : K.Node => |r j|) K.dir
  rw [z,map_zero,eq_comm,Complex.ofReal_eq_zero] at w
  refine ne_of_gt ?_ w
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (abs_nonneg _) j.2.1.1.le)
    ⟨i,Finset.mem_univ _,mul_pos (abs_pos.mpr n) i.2.1.1⟩

end ChamberC

end SymbolComplex

end QINilpotent.PaperII
