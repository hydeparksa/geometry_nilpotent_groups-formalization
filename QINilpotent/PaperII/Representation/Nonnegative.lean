module

public import QINilpotent.PaperII.Representation.Constraint
public import QINilpotent.PaperII.Representation.Limit

/-! The positive cone over the compact orbit is closed. A negative
coefficient on the identity component would put the antipode on that orbit. -/
@[expose] public section
namespace QINilpotent.PaperII.Representation
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    {G H : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {ρ : Rep G W} {v w : W} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ}

def cone (ρ : Rep G W) (w : W) : Set W :=
  {z | ∃ B ∈ principal (K G), z = ‖z‖ • ρ.act B w}

theorem cone_closed (hg : ClosedGroup G) (ρ : Rep G W) (w : W) : IsClosed (cone ρ w) := by
  have : CompactSpace (principal (K G)) := isCompact_iff_compactSpace.mp hg.compact_principal
  let f (z : principal (K G) × W) := ‖z.2‖ • ρ.act z.1.val w
  have c : Continuous f := continuous_snd.norm.smul
    ((ρ.vector_cont w).comp (continuous_subtypeVal.comp continuous_fst))
  have e : cone ρ w = Prod.snd '' {z : principal (K G) × W | z.2 = f z} := by
    ext v
    constructor
    · rintro ⟨B,hB,h⟩
      exact ⟨(⟨B,hB⟩,v),h,rfl⟩
    · rintro ⟨⟨B,v⟩,h,rfl⟩
      exact ⟨B.val,B.property,h⟩
  rw [e]
  exact isClosedMap_snd_of_compactSpace _ (isClosed_eq continuous_snd c)

theorem cone_smul {c : ℝ} (h : 0 ≤ c) (a : v ∈ cone ρ w) : c • v ∈ cone ρ w := by
  obtain ⟨B,b,e⟩ := a
  refine ⟨B,b,?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h,mul_smul,← e]

theorem Ray.nonnegative (h : Ray ρ D μ w) (t : Torus G T) (hg : ClosedGroup G)
    (p : PolarGroup G) (r : Regular G D) (i : Intermediate G H) (q : NonnegativeOn ρ w D H)
    (a : A ∈ principal G) : 0 ≤ ⟪w,ρ.act A w⟫ := by
  have v : ⟪w,ρ.act A w⟫ • w ∈ cone ρ w := by
    apply (cone_closed hg ρ w).mem_of_tendsto (h.limit t hg p r a)
    apply Eventually.of_forall
    intro s
    apply cone_smul (inv_nonneg.mpr (Real.exp_pos _).le)
    rw [← ρ.product (hg.line (t.le D.property) s) (principal_sub _ a)]
    exact h.compact t hg p r (principal_mul (hg.line_principal (t.le D.property) s) a)
  by_contra! d
  obtain ⟨B,b,e⟩ := v
  apply h.no_antipode t hg p r i q (i.orthogonal.includes b)
  rw [norm_smul,Real.norm_eq_abs,abs_of_neg d,h.unit,mul_one,neg_smul] at e
  have z := congrArg (⟪w,ρ.act A w⟫⁻¹ • ·) e
  rw [inv_smul_smul₀ d.ne,smul_neg,inv_smul_smul₀ d.ne] at z
  exact (neg_neg _).symm.trans (congrArg Neg.neg z.symm)

/-- Paper II, Lemma red:ray. The proof applies to any transpose-compatible
real representation of the indicated kind, and to all intermediate subgroups. -/
theorem red_ray (hg : ClosedGroup G) (p : PolarGroup G) (t : Torus G T) (r : Regular G D)
    (i : Intermediate G H) (h : Ray ρ D μ w) (q : NonnegativeOn ρ w D H)
    (a : A ∈ operators H) : 0 ≤ ⟪w,ρ.act A w⟫ := by
  obtain ⟨B,b,C,c,m,rfl⟩ := t.factor_intermediate hg p r i a
  obtain ⟨n,k⟩ := mem_Mstar.mp c
  rw [ρ.product (principal_sub _ b) (mem_K.mp n.orthogonal).1,
    ← ContinuousLinearMap.adjoint_inner_left,← ρ.adj,real_inner_comm,
    h.coefficient (h.translated t hg n k) t hg p r (adj_principal p b),real_inner_comm w (ρ.act C w)]
  exact mul_nonneg (h.nonnegative t hg p r i q (adj_principal p b)) (q C c m)

end QINilpotent.PaperII.Representation
