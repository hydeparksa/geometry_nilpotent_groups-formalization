module

public import QINilpotent.PaperII.SymbolPresentationIdeal.Basic
public import QINilpotent.PaperII.SymbolLossLie.Read

/-! Linear functionals on complex two-chains corresponding to alternating scalar forms. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Presentation
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k r q : ℕ}
    {u v : V} {C : Chain L n} {B : Chain L (n+1)}
    {A : L →L[ℝ] L} {X B P : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H 1 q M}
variable {T U : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {χ ψ : T →ₗ[ℝ] ℝ}
variable {Γ : ChamberC H (Axes (fullGroup H.horizontal) T U)}
    {β γ : Axes (fullGroup H.horizontal) T U → ℝ}
variable {F A' Z W : V →L[ℝ] V}
variable {d : Aligned H Y U}
variable {η : Axes (fullGroup H.horizontal) T U → ℝ} {a : Adjusts d F}
variable {u₁ v₁ : Vec M} {l : Dual ℂ (Vec M)}
open Stratified
variable {f g z : Free (Vec V)} {P₁ : Gauge H 1} {B₂ : Vec (Chain L 2)} {C₃ : Vec (Chain L 3)}

noncomputable def realForm (b : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) (s : ∀ x, b x x = 0) : Form L 2 where
  toFun v := b (v 0) (v 1)
  map_update_add' v j x y := by fin_cases j <;> simp
  map_update_smul' v j t x := by fin_cases j <;> simp
  map_eq_zero_of_eq' v j k h e := by
    have q : v 0 = v 1 := by
      fin_cases j <;> fin_cases k <;> first | exact h | exact h.symm | exact (e rfl).elim
    rw [q,s]
  cont := SymbolLoss.bilinear_continuous b

omit [FiniteDimensional ℝ L] in
noncomputable def restrictForm (b : Vec L →ₗ[ℂ] Vec L →ₗ[ℂ] ℂ) (l : ℂ →ₗ[ℝ] ℝ) :
    L →ₗ[ℝ] L →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => l (b (inc x) (inc y)))
    (by intros;rw [map_add,map_add,LinearMap.add_apply,map_add])
    (by
      intro r x y
      rw [map_smul,cast_smul,map_smul,LinearMap.smul_apply,← cast_smul,map_smul])
    (by intros;rw [map_add,map_add,map_add])
    (by intro r x y;rw [map_smul,cast_smul,map_smul,← cast_smul,map_smul])

theorem functional (b : Vec L →ₗ[ℂ] Vec L →ₗ[ℂ] ℂ) (s : ∀ x, b x x = 0) :
    ∃ l : Dual ℂ (Vec (Chain L 2)), ∀ x y, l (pair x y) = b x y := by
  let r (l : ℂ →ₗ[ℝ] ℝ) := realForm (restrictForm b l) (fun x => by
    change l (b (inc x) (inc x)) = 0
    rw [s,map_zero])
  let p : Chain L 2 →ₗ[ℝ] ℂ := {
    toFun C := C (r Complex.reLm) + Complex.I * (C (r Complex.imLm) : ℂ)
    map_add' x y := by
      change ((x _ + y _ : ℝ) : ℂ) + Complex.I * ((x _ + y _ : ℝ) : ℂ) = _
      rw [Complex.ofReal_add,Complex.ofReal_add,mul_add]
      abel
    map_smul' t x := by
      change ((t * x _ : ℝ) : ℂ) + Complex.I * ((t * x _ : ℝ) : ℂ) = _
      rw [Complex.ofReal_mul,Complex.ofReal_mul,RingHom.id_apply,cast_smul,smul_eq_mul]
      ring }
  refine ⟨extC p,fun x y => ?_⟩
  induction x using vec_induction with
  | add v w u t => rw [map_add,LinearMap.add_apply,map_add,u,t,map_add,LinearMap.add_apply]
  | mul t v u => rw [map_smul,LinearMap.smul_apply,map_smul,u,map_smul,LinearMap.smul_apply]
  | real v =>
    induction y using vec_induction with
    | add z x u t => rw [map_add,map_add,u,t,map_add]
    | mul t x u => rw [map_smul,map_smul,u,map_smul]
    | real w =>
      rw [pair,base₂_inc,base_inc,extC_inc]
      change ((b (inc v) (inc w)).re : ℂ) + Complex.I * (b (inc v) (inc w)).im = _
      rw [mul_comm,Complex.re_add_im]

end SymbolComplex.Presentation

end QINilpotent.PaperII
