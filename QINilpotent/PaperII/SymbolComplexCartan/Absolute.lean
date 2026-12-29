module

public import QINilpotent.PaperII.SymbolComplexCartan.Aligned
public import QINilpotent.PaperII.ShortTop.Absolute

/-! The real line hypothesis gives absolute irreducibility in the tensor model. -/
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
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {X B P : V →L[ℝ] V}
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

noncomputable def join (E : Type*) [AddCommMonoid E] [Module ℝ E] : E × E →ₗ[ℝ] Vec E where
  toFun p := inc p.1 + Complex.I • inc p.2
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,smul_add]
    ac_rfl
  map_smul' t p := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_add,RingHom.id_apply]
    rw [smul_comm Complex.I t]

theorem absolute (p : Generated (fullGroup H.horizontal) Y χ)
    (l : finrank ℝ (hSpace T χ) = 1) : Absolute H := by
  intro S f
  let W := (S.restrictScalars ℝ).comap (join V)
  have j (x y : V) (m : (x,y) ∈ W) : (-y,x) ∈ W := by
    change inc x + Complex.I • inc y ∈ S at m
    change inc (-y) + Complex.I • inc x ∈ S
    have a := Submodule.smul_mem S Complex.I m
    rwa [smul_add,smul_smul,Complex.I_mul_I,neg_one_smul,add_comm,← map_neg] at a
  have act (X) (v : X ∈ derived (alg (fullGroup H.horizontal))) (x y : V)
      (m : (x,y) ∈ W) : (X x,X y) ∈ W := by
    change inc x + Complex.I • inc y ∈ S at m
    change inc (X x) + Complex.I • inc (X y) ∈ S
    have a := f _ (mem_inc.mpr v) _ m
    rwa [dv_inc,map_add,map_smul,base_inc,base_inc] at a
  rcases Short.absolute p l W j act with h|h
  · left
    apply eq_bot_iff.mpr
    intro x m
    have v : (re x,im x) ∈ W := by
      change inc (re x) + Complex.I • inc (im x) ∈ S
      rwa [expansion]
    have w : (re x,im x) = 0 := by simpa using h.le v
    rw [Submodule.mem_bot]
    exact (expansion x).symm.trans ((congrArg (join V) w).trans (map_zero _))
  right
  apply top_unique
  intro x _
  have v : (re x,im x) ∈ W := h.ge Submodule.mem_top
  change inc (re x) + Complex.I • inc (im x) ∈ S at v
  rwa [expansion] at v

theorem ChamberC.highest (K : ChamberC H ι) (p : Generated (fullGroup H.horizontal) Y χ) :
    ∃ μ ρ, K.Highest μ ρ := by
  obtain ⟨x,_,n⟩ := mem_weights.mp p.highest.occurs
  have v : inc x ≠ 0 := fun t => n (inc_injective (t.trans (map_zero inc).symm))
  have r : (euclid V).h (inc x) ≠ 0 := fun t =>
    (euclid V).h_ne v (by rw [t,LinearMap.zero_apply])
  obtain ⟨f⟩ := K.diagonal.frame
  obtain ⟨j,m⟩ := ChamberC.Spectrum_max (K := K) f r
  refine ⟨_,f.basis.coord j,?_,f.coord j,?_⟩
  · intro b
    simpa using LinearMap.congr_fun b (f.basis j)
  rintro X ⟨a,z,h,u⟩ y
  have b : (f.basis.coord j).comp (dv H X) = 0 := by
    apply f.test
    intro k
    change f.basis.coord j (dv H X (f.basis k)) = 0
    have d := (diffV _).leibnizC (K.in_alg K.dir) (mem_algebra (closed_full H) a)
      (f.basis k)
    change K.hor K.dir (dv H X (f.basis k)) =
      dv H X (K.hor K.dir (f.basis k)) + dv H (comm V (K.axis K.dir) X) (f.basis k) at d
    have e := congrArg (f.basis.coord j) d
    rw [f.eig k K.dir,u,map_smul,map_smul,LinearMap.smul_apply,← add_smul,f.coord j K.dir,
      map_smul,smul_eq_mul] at e
    by_contra v
    have l := m _ ⟨_,f.basis.ne_zero k,f.eig k⟩
    rw [← Complex.ofReal_add] at e
    have t := Complex.ofReal_injective (mul_right_cancel₀ v e)
    linarith
  exact LinearMap.congr_fun b y

end SymbolComplex

end QINilpotent.PaperII
