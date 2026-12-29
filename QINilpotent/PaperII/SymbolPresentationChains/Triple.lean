module

public import QINilpotent.PaperII.SymbolPresentationIdeal.Basic

/-! The boundary in degrees two and three, with the sign convention of the invariant forms. -/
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

theorem point_inj (v : point x' = 0) : x' = 0 := by
  by_contra n
  obtain ⟨l,m⟩ := Module.Projective.exists_dual_ne_zero ℂ n
  let a : Form L 0 := {
    toFun := fun _ => 1
    map_update_add' := fun _ j => Fin.elim0 j
    map_update_smul' := fun _ j => Fin.elim0 j
    map_eq_zero_of_eq' := fun _ j => Fin.elim0 j
    cont := continuous_const }
  have t := point_con l x'
  rw [v,map_zero] at t
  have b := inc_injective (((smul_eq_zero.mp t.symm).resolve_left m).trans (map_zero inc).symm)
  exact one_ne_zero (show (1:ℝ) = 0 from DFunLike.congr_fun b a)

theorem swap (x y : Vec L) : pair x y = -pair y x := by
  induction x using vec_induction with
  | add v w p q => rw [map_add,LinearMap.add_apply,p,q,map_add,neg_add]
  | mul t v p => rw [map_smul,LinearMap.smul_apply,p,map_smul,smul_neg]
  | real v =>
    induction y using vec_induction with
    | add z x p q => rw [map_add,p,q,map_add,LinearMap.add_apply,neg_add]
    | mul t x p => rw [map_smul,p,map_smul,LinearMap.smul_apply,smul_neg]
    | real w =>
      rw [pair,base₂_inc,base_inc,base₂_inc,base_inc,SymbolLoss.pair_swap,map_smul,neg_one_smul]

theorem alternating (x : Vec L) : pair x x = 0 :=
  (smul_eq_zero.mp (show (2 : ℂ) • pair x x = 0 by
    rw [two_smul,← eq_neg_iff_add_eq_zero]; exact swap x x)).resolve_left (by norm_num)

omit [FiniteDimensional ℝ V] in
theorem triple_real (H : Stratified e D i c) (x y z : L) :
    boundaryMap H 2 (insertAt 2 x (SymbolLoss.pair y z)) + SymbolLoss.pair (e.ad x y) z +
      SymbolLoss.pair y (e.ad x z) = SymbolLoss.pair x (e.ad y z) := by
  rw [SymbolLoss.pair_swap y (e.ad x z),SymbolLoss.pair_swap x (e.ad y z)]
  apply ContinuousLinearMap.ext
  intro l
  change boundaryMap H 2 (insertAt 2 x (SymbolLoss.pair y z)) l + l ![e.ad x y,z] +
    (-1:ℝ)* l ![e.ad x z,y] = (-1:ℝ)* l ![e.ad y z,x]
  rw [boundary_apply]
  change ce e l ![x,y,z] + l ![e.ad x y,z] + (-1:ℝ)* l ![e.ad x z,y] = (-1:ℝ)* l ![e.ad y z,x]
  rw [ce_apply H,terms,Fin.sum_univ_two,
    show Finset.Ici (0 : Fin 2) = Finset.univ by decide,Fin.sum_univ_two,
    show Finset.Ici (1 : Fin 2) = {1} by decide,Finset.sum_singleton]
  have a : (0 : Fin 2).removeNth ((0 : Fin 2).castSucc.removeNth ![x,y,z]) = ![z] := by
    ext j;fin_cases j;rfl
  have b : (1 : Fin 2).removeNth ((0 : Fin 2).castSucc.removeNth ![x,y,z]) = ![y] := by
    ext j;fin_cases j;rfl
  have d : (1 : Fin 2).removeNth ((1 : Fin 2).castSucc.removeNth ![x,y,z]) = ![x] := by
    ext j;fin_cases j;rfl
  rw [a,b,d]
  change -(((-1:ℤ)^0 • l ![e.ad x y,z] + (-1:ℤ)^1 • l ![e.ad x z,y]) +
    (-1:ℤ)^2 • l ![e.ad y z,x]) + _ + _ = _
  norm_num
  ring

omit [FiniteDimensional ℝ V] in
theorem triple (H : Stratified e D i c) (x y z : Vec L) :
    bd H 2 (ins 2 x (pair y z)) + pair (bracketC e x y) z + pair y (bracketC e x z) =
      pair x (bracketC e y z) := by
  induction x using vec_induction with
  | add v w p q => simp only [map_add,LinearMap.add_apply,← p,← q]; abel
  | mul t v p => simp only [map_smul,LinearMap.smul_apply,← p,smul_add]
  | real v =>
    induction y using vec_induction with
    | add y w p q => simp only [map_add,LinearMap.add_apply,← p,← q]; abel
    | mul t w p => simp only [map_smul,LinearMap.smul_apply,← p,smul_add]
    | real w =>
      induction z using vec_induction with
      | add z a p q => simp only [map_add,← p,← q]; abel
      | mul t z p => simp only [map_smul,← p,smul_add]
      | real z =>
        simp only [pair,base₂_inc,base_inc,ins_inc,bd]
        rw [← map_add,← map_add]
        exact congrArg inc (triple_real H v w z)

end SymbolComplex.Presentation

end QINilpotent.PaperII
