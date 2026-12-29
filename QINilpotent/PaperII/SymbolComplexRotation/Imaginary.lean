module

public import QINilpotent.PaperII.SymbolComplexRotation.Restriction

/-! Imaginary roots have equal sign at both compact poles by the second variation. -/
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
    {A : L →L[ℝ] L} {X B P : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}
variable {T U : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {χ ψ : T →ₗ[ℝ] ℝ}
variable {Γ : ChamberC H (Axes (fullGroup H.horizontal) T U)}
    {β γ : Axes (fullGroup H.horizontal) T U → ℝ}
variable {F A' Z W : V →L[ℝ] V}
variable {d : Aligned H Y U}

def Imaginary (Z : V →L[ℝ] V) (r : ℝ) (X : Vec (V →L[ℝ] V)) :=
  Complex.I • comm V (inc Z) X = (r : ℂ) • X

variable {b t : ℝ}

omit [FiniteDimensional ℝ V] in
theorem Imaginary.parts (p : Imaginary Z b X') :
    br Z (re X') = b • im X' ∧ -(br Z (im X')) = b • re X' := by
  have v := p
  unfold Imaginary at v
  rw [← cast_smul,comm,base₂_inc,← expansion X',map_add,map_smul,base_inc,base_inc,smul_add,
    smul_smul,Complex.I_mul_I,neg_one_smul,expansion] at v
  constructor
  · have e := congrArg im v
    simpa only [map_add,map_neg,im_inc,im_smul,Complex.I_im,map_smul,one_smul,neg_zero,add_zero] using e
  have e := congrArg re v
  simpa only [map_add,map_neg,re_inc,re_smul,Complex.I_re,map_smul,zero_smul,zero_add] using e

omit [FiniteDimensional ℝ V] in
theorem Imaginary.im_ne (p : Imaginary Z b X') (v : X' ≠ 0) (n : b ≠ 0) : im X' ≠ 0 := by
  intro z
  have u := p.parts.2
  rw [z,map_zero,neg_zero] at u
  exact v (by rw [← expansion X',z,(smul_eq_zero.mp u.symm).resolve_left n,map_zero,smul_zero,add_zero])

theorem Aligned.imaginary (d : Aligned H Y U) (v : d.K.At β X') (q : SplitAt (0 : T →ₗ[ℝ] ℝ) X') :
    Imaginary d.pole (β d.K.dir) X' := by
  have t := v.2 d.K.dir
  have z := q ⟨d.K.dir.1.val,d.K.dir.1.property.1⟩
  rw [LinearMap.zero_apply,Complex.ofReal_zero,zero_smul] at z
  rw [ChamberC.adj,d.axis,axis_apply,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
    show comm V (inc d.K.dir.1.val) X' = 0 from z,zero_add] at t
  exact t

theorem Adjusts.imaginary (a : Adjusts d F) (p : Imaginary Z b X') :
    Imaginary (rot F Z) b (base (rot F) X') := by
  unfold Imaginary
  rw [← base_inc,← a.bracket,← map_smul,p,map_smul]

theorem Aligned.product (d : Aligned H Y U) (m : MaxSkew (fullGroup H.horizontal) T Z W)
    (z : Z ∈ U) (w : W ∈ U) (v : X' ∈ algebraC (fullGroup H.horizontal))
    (q : SplitAt (0 : T →ₗ[ℝ] ℝ) X') (n : X' ≠ 0) (r : t ≠ 0)
    (a : Imaginary Z b X') (h : Imaginary W t X') : 0 ≤ b * t := by
  have j := (d.chamber.torus.neutral_sum d.chamber.closed d.chamber.polar).ge (q.parts v).1
  obtain ⟨D,u,P,p,e⟩ := Submodule.mem_sup.mp j
  have y (A) (k : A ∈ U) (r) (g : Imaginary A r X') : br P A = - (r • im X') := by
    have l := g.parts.1
    rw [← e,map_add,d.compact.split k u,zero_add] at l
    rw [br_skew,l]
  have s := (d.chamber.closed.skew_iff.mp p.2).2
  have x := second_variation s (m P p.1.1 s (mem_neutral.mp p.1).2)
  rw [y Z z b a,y W w t h,map_neg frob,LinearMap.neg_apply,map_neg,neg_neg,
    map_smul frob,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc] at x
  exact nonneg_of_mul_nonneg_left x (frob_pos (h.im_ne n r))

end SymbolComplex

end QINilpotent.PaperII
