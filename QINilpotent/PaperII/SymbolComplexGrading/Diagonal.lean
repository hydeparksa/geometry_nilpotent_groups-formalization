module

public import QINilpotent.PaperII.SymbolComplexGrading.Pure

/-! Products of homogeneous weight vectors span the whole exterior algebra. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct RealInnerProductSpace InnerProduct ContDiff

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

theorem pureC_zero (K : ChamberC H ι) (μ : ι → ℝ) (v : Fin 0 → L) :
    PureC K μ 0 0 (inc (simple v)) := by
  have t (A : L →L[ℝ] L) : pushChain A _ (simple v) = simple v := by
    have z : A ∘ v = v := funext fun j => j.elim0
    exact congrArg Forms.simple z
  constructor
  · rw [degree,mem_inc]
    change chainWeight e D 0 (simple v)
    intro r hr b
    rw [pow_zero,one_smul]
    exact DFunLike.congr_fun (t (D.linear e r)) b
  intro s
  rw [label_def,Nat.cast_zero,zero_mul,Pi.zero_apply,sub_zero,Complex.ofReal_zero,zero_smul]
  change dc H 0 (K.axis s) (inc (simple v)) = 0
  refine sub_induction (motive := fun Z => dc H 0 Z (inc (simple v)) = 0) (K.in_alg s) ?_ ?_ ?_
  · intro X u
    rw [dc,Diff.dc_inc,base_inc]
    have w := (diffC H 0).atZero u (simple v)
    simp only [actC,t] at w
    have z : Tangent (fun _ => simple v) 0 := by
      intro l
      rw [map_zero]
      exact hasDerivAt_const _ _
    rw [w.unique z,map_zero]
  · intro x y a b
    rw [map_add,LinearMap.add_apply,a,b,add_zero]
  intro r x a
  rw [map_smul,LinearMap.smul_apply,a,smul_zero]

theorem chains_top {U : Submodule ℂ (Vec (Chain L n))}
    (h : ∀ v, inc (simple v) ∈ U) : U = ⊤ := by
  let S := (U.restrictScalars ℝ).comap inc
  have w : (⊤ : Submodule ℝ (Chain L n)) ≤ S := by
    rw [← part_top n]
    exact part_le fun v _ => h v
  apply top_unique
  intro C t
  clear t
  induction C using vec_induction with
  | real v => exact w Submodule.mem_top
  | add x y a b => exact U.add_mem a b
  | mul t x a => exact U.smul_mem t a

theorem ins_top {U : Submodule ℂ (Vec (Chain L (n+1)))}
    (h : ∀ x C, ins n x C ∈ U) : U = ⊤ := by
  apply chains_top
  intro v
  have t := h (inc (v 0)) (inc (simple (Fin.tail v)))
  rw [ins_inc,base_inc,insert_simple,show Matrix.vecCons (v 0) (Fin.tail v) = v from
    Fin.cons_self_tail v] at t
  exact t

def pureSet (K : ChamberC H ι) (μ : ι → ℝ) (n : ℕ) :=
  {C : Vec (Chain L n) | ∃ q δ, PureC K μ q δ C}

theorem pureC_span (K : ChamberC H ι) (μ : ι → ℝ) (n : ℕ) :
    Submodule.span ℂ (pureSet K μ n) = ⊤ := by
  induction n with
  | zero =>
    exact chains_top (fun v => Submodule.subset_span ⟨_,_,pureC_zero K μ v⟩)
  | succ n ih =>
    let S := Submodule.span ℂ (pureSet K μ (n+1))
    apply ins_top
    intro x C
    suffices (⊤ : Submodule ℂ (Vec L)) ≤ S.comap ((ins n).flip C) from this Submodule.mem_top
    rw [← lettersC_span K μ]
    apply Submodule.span_le.mpr
    rintro u ⟨_,_,a⟩
    suffices (⊤ : Submodule ℂ (Vec (Chain L n))) ≤ S.comap (ins n u) from this Submodule.mem_top
    rw [← ih]
    apply Submodule.span_le.mpr
    rintro B ⟨_,_,b⟩
    exact Submodule.subset_span ⟨_,_,b.ins a⟩

theorem ChamberC.ch_spectrum (K : ChamberC H ι) (n : ℕ) : Nonempty (Spectrum (K.ch n)) :=
  ⟨(frame_of_span (A := K.ch n) (pureC_span K 0 n) (by
    rintro C ⟨_,_,h⟩
    exact ⟨_,h.wt⟩)).choose⟩

end SymbolComplex

end QINilpotent.PaperII
