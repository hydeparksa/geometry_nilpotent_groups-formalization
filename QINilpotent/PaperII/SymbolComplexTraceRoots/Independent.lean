module

public import QINilpotent.PaperII.SymbolComplexTraceRoots.Obtuse

/-! Independence of the simple roots without any self-adjointness hypothesis on the chosen Cartan. -/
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
variable {E F J : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup J] [Module ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}
namespace TraceRoots
variable {β γ : ι → ℝ} {Z' : Vec (V →L[ℝ] V)}
    {A' : Spectrum K.hor}

variable (p : PolarGroup (fullGroup H.horizontal))

noncomputable def normal (i : K.Node) := (rootPair p i.2.1).some.axis

theorem normal_value (i : K.Node) (j : ι) :
    traceForm V (normal p i) (K.axis j) = i.val j := (rootPair p i.2.1).some.value j

theorem normal_off (b a : K.Node) (d : b ≠ a) :
    (traceForm V (normal p b) (normal p a)).re ≤ 0 :=
  (rootPair p a.2.1).some.nonpos p (rootPair p b.2.1).some a.2 b.2 (fun t => d (Subtype.ext t.symm))

noncomputable def normalSum (r : K.Node → ℝ) :=
  ∑ i, (r i : ℂ) • normal p i

theorem sum_value (r : K.Node → ℝ) (t : ι) :
    traceForm V (normalSum p r) (K.axis t) = ((∑ b, r b • b.val) t : ℂ) := by
  simp only [normalSum,map_sum,map_smul,LinearMap.smul_apply,LinearMap.sum_apply,normal_value,
    smul_eq_mul,Finset.sum_apply,Pi.smul_apply,Complex.ofReal_sum,Complex.ofReal_mul]

theorem sum_real (r : K.Node → ℝ) : RealElement K (normalSum p r) :=
  ⟨Submodule.sum_mem _ (fun b _ => Submodule.smul_mem _ _ (rootPair p b.2.1).some.mem),
    fun t => by rw [sum_value,Complex.ofReal_im]⟩

theorem sum_pair (r : K.Node → ℝ) (Z : Vec (V →L[ℝ] V)) :
    (traceForm V (normalSum p r) Z).re =
      ∑ i, r i * (traceForm V (normal p i) Z).re := by
  simp only [normalSum,map_sum,map_smul,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul,
    Complex.re_sum,Complex.re_ofReal_mul]

theorem sum_norm (r : K.Node → ℝ) :
    (traceForm V (normalSum p r) (normalSum p r)).re =
      ∑ i, ∑ j, (r i * r j) * (traceForm V (normal p j) (normal p i)).re := by
  rw [sum_pair]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [traceForm_symm,sum_pair,Finset.mul_sum]
  simp only [mul_assoc]

theorem sum_zero (r : K.Node → ℝ) (d : ∑ i, r i • i.val = 0) : normalSum p r = 0 := by
  by_contra v
  have t : K.cartan ≤ (traceForm V (normalSum p r)).ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    change traceForm V (normalSum p r) (K.axis j) = 0
    rw [sum_value,d,Pi.zero_apply,Complex.ofReal_zero]
  have z := LinearMap.mem_ker.mp (t (sum_real p r).mem)
  exact ((sum_real p r).positive v).ne (by rw [z,Complex.zero_re])

theorem sum_bound (r : K.Node → ℝ) :
    (traceForm V (normalSum p (fun i => |r i|)) (normalSum p (fun i => |r i|))).re ≤
      (traceForm V (normalSum p r) (normalSum p r)).re := by
  rw [sum_norm,sum_norm]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases z : j = i
  · subst j
    rw [abs_mul_abs_self]
  rw [← abs_mul]
  exact mul_le_mul_of_nonpos_right (le_abs_self _) (normal_off p j i z)

include p in
theorem simple_independent (K : ChamberC H ι) : LinearIndependent ℝ (fun i : K.Node => i.val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro r t i
  by_contra n
  have u := sum_bound p r
  rw [sum_zero p r t,map_zero,Complex.zero_re] at u
  refine ((sum_real p (fun j => |r j|)).positive ?_).not_ge u
  intro z
  have w := sum_value p (fun j : K.Node => |r j|) K.dir
  rw [z,map_zero,LinearMap.zero_apply,eq_comm,Complex.ofReal_eq_zero] at w
  refine ne_of_gt ?_ w
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (abs_nonneg _) j.2.1.1.le)
    ⟨i,Finset.mem_univ _,mul_pos (abs_pos.mpr n) i.2.1.1⟩

end TraceRoots

end SymbolComplex

end QINilpotent.PaperII
