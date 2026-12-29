module

public import QINilpotent.PaperII.SymbolComplexRoots.Line

/-! The weight deficit of each homogeneous bracket word is a sum of horizontal deficits. -/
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

noncomputable def label (q : ℕ) (μ δ : ι → ℝ) : ι → ℝ := q • μ - δ

theorem label_def (q : ℕ) (μ δ : ι → ℝ) (t : ι) : label q μ δ t = q * μ t - δ t := by
  rw [label,Pi.sub_apply,Pi.smul_apply,nsmul_eq_mul]

theorem label_add (j k : ℕ) (μ δ σ : ι → ℝ) :
    label (j+k) μ (δ+σ) = label j μ δ + label k μ σ := by
  rw [label,label,label,add_smul]
  abel

structure LetterC (K : ChamberC H ι) (μ : ι → ℝ) (k : ℕ) (δ : ι → ℝ) (x : Vec L) : Prop where
  layer : x ∈ SymbolComplex.layer e i k
  wt : Eig K.lie (label (k+1) μ δ) x
  gap : δ ∈ K.gaps μ

theorem letter_first (K : ChamberC H ι) (μ : ι → ℝ) (a : Eig K.hor σ u') (n : u' ≠ 0) :
    LetterC K μ 0 (μ-σ) (base i u') := by
  refine ⟨layer_first _ _ _,?_,AddSubmonoid.subset_closure ⟨_,⟨_,n,a⟩,rfl⟩⟩
  rw [label,zero_add,one_smul,sub_sub_cancel]
  exact a.image (base i) (fun t => action_i H (K.in_alg t))

theorem LetterC.ad (b : LetterC K μ j δ x') (a : LetterC K μ k σ y') :
    LetterC K μ (j+k+1) (δ+σ) (bracketC e x' y') := by
  refine ⟨mem_map₂ (b := bracketR e) (fun _ _ h t => H.ad_mem h t) b.layer a.layer,?_,
    (K.gaps μ).add_mem b.gap a.gap⟩
  rw [show j+k+1+1 = j+1+(k+1) by omega,label_add]
  intro t
  change dl H (K.axis t) (bracketC e x' y') = _
  rw [show dl H (K.axis t) (bracketC e x' y') =
      bracketC e (K.lie t x') y' + bracketC e x' (K.lie t y') from
    action_bracket H (K.in_alg t) x' y',b.wt t,a.wt t,map_smul,LinearMap.smul_apply,map_smul,
    ← add_smul,Pi.add_apply,Complex.ofReal_add]

def lettersC (K : ChamberC H ι) (μ : ι → ℝ) : Set (Vec L) := {x | ∃ k δ, LetterC K μ k δ x}

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem generate_lie (S : Submodule ℂ (Vec L)) (h : ∀ u, base i u ∈ S)
    (b : ∀ x ∈ S, ∀ y ∈ S, bracketC e x y ∈ S) (H : Stratified e D i c) : S = ⊤ := by
  let U := (S.restrictScalars ℝ).comap inc
  have p : U = ⊤ := by
    refine H.eq_top (fun v => h (inc v)) ?_
    intro v x a
    change inc (e.ad (i v) x) ∈ S
    have d := b _ (h (inc v)) _ (show inc x ∈ S from a)
    rw [base_inc,bracketC,base₂_inc,base_inc] at d
    exact d
  apply top_unique
  intro x hx
  clear hx
  induction x using vec_induction with
  | real x => exact (show x ∈ U from p.symm ▸ Submodule.mem_top)
  | add x y t u => exact S.add_mem t u
  | mul t x a => exact S.smul_mem t a

theorem lettersC_span (K : ChamberC H ι) (μ : ι → ℝ) :
    Submodule.span ℂ (lettersC K μ) = ⊤ := by
  let S := Submodule.span ℂ (lettersC K μ)
  refine generate_lie S ?_ ?_ H
  · intro u
    suffices (⊤ : Submodule ℂ (Vec V)) ≤ S.comap (base i) from this Submodule.mem_top
    rw [← K.diagonal]
    apply Submodule.span_le.mpr
    rintro x ⟨σ,t⟩
    by_cases v : x = 0
    · rw [v]; exact Submodule.zero_mem _
    exact Submodule.subset_span ⟨_,_,letter_first K μ t v⟩
  intro x a y b
  have t {z : Vec L} (d : z ∈ lettersC K μ) : bracketC e z y ∈ S := by
    obtain ⟨_,_,u⟩ := d
    suffices S ≤ S.comap (bracketC e z) from this b
    apply Submodule.span_le.mpr
    rintro w ⟨_,_,v⟩
    exact Submodule.subset_span ⟨_,_,u.ad v⟩
  suffices S ≤ S.comap ((bracketC e).flip y) from this a
  exact Submodule.span_le.mpr fun _ h => t h

end SymbolComplex

end QINilpotent.PaperII
