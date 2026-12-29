module

public import QINilpotent.PaperII.SymbolLossLie.Obstruction

/-! With no obstruction left in degree q, only the restriction to that layer has to be changed. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolLoss
open SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {b₁ : V ≃ₗ[ℝ] V} {A₁ : L →L[ℝ] L}
variable {M : Type uv} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {r s : M} {w : M →ₗ[ℝ] ℂ} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}
    {R : Cohomology H 1 q M} {d : Line Y μ}
    {X U : V →L[ℝ] V} {B₂ : Chain L 2}
    {C₁ : Chain L 1} {C₃ : Chain L 3}
    {ξ : L →L[ℝ] ℝ}
variable {W : Type*} [LieRing W] [LieAlgebra ℝ W] [FiniteDimensional ℝ W]
    {f : V →ₗ[ℝ] W} {F : L →ₗ[ℝ] W} {A : End ℝ W}
variable (g : Generated (fullGroup H.horizontal) Y μ)

omit [FiniteDimensional ℝ V] in
theorem cut_weight (H : Stratified e D i c) (q : ℕ) (C : Chain L n) :
    chainWeight e D q (cut H n q C) := by
  intro r p a
  change C (project H n q (a.compContinuousLinearMap (D.linear e r))) =
    r^q • C (project H n q a)
  rw [project_scale H _ p,map_smul]

omit [FiniteDimensional ℝ V] in
theorem pair_weight (H : Stratified e D i c) (a : x ∈ stratum e i j) (b : y ∈ stratum e i k) :
    chainWeight e D (j+1+(k+1)) (pair x y) := by
  intro r p
  have eq : pushChain (D.linear e r) 2 (pair x y) = r^(j+1+(k+1)) • pair x y := by
    rw [pair_push,H.weight a p,H.weight b p,map_smul pair,LinearMap.smul_apply,map_smul,smul_smul,
      ← pow_add]
  exact DFunLike.congr_fun eq

variable [IsIsometricSMul G G] (bad : ¬ globalAffinity D) {m : ℕ}
    (model : Model H d m f) (p : Approx H f q F)
include g bad model p

theorem Model.fill : ∃ J : L →ₗ[ℝ] W, ∀ ⦃j x k y⦄, x ∈ stratum e i j → y ∈ stratum e i k →
    j+1+(k+1) = q → J (e.ad x y) = ⁅F x,F y⁆ := by
  let a := (boundaryMap H 1).comp (cut H 2 q)
  let b := (read F).comp (cut H 2 q)
  have w : a.ker ≤ b.ker := fun _ h => model.vanish g bad p
    ⟨(cycle_iff H).mpr h,cut_weight H q _⟩
  obtain ⟨l,h⟩ := factor_add w
  refine ⟨(-1:ℝ) • l.comp point,?_⟩
  intro j x k y u v s
  have z := h (pair x y)
  have t : chainWeight e D q (pair x y) := s ▸ pair_weight H u v
  dsimp only [a,b,LinearMap.comp_apply] at z
  rw [cut_on H t,pair_boundary H,map_smul,read_pair] at z
  exact z

theorem Model.next (h : 2 ≤ q) : ∃ J : L →ₗ[ℝ] W, Approx H f (q+1) J := by
  obtain ⟨J,u⟩ := model.fill g bad p
  let P := F + (J-F).comp (H.layer (q-1))
  have old {j x} (a : x ∈ stratum e i j) (l : j+1 < q) : P x = F x := by
    rw [show P x = F x + (J-F) (H.layer (q-1) x) from rfl,
      H.layer_zero (by omega) a,map_zero,add_zero]
  refine ⟨P,fun v => (old (mem_first_stratum e i v) (by omega)).trans (p.first v),?_⟩
  intro j x k y a b r
  rw [old a (by omega),old b (by omega)]
  have t := H.ad_mem a b
  by_cases z : j+1+(k+1) = q
  · have s : e.ad x y ∈ stratum e i (q-1) := by rwa [show q-1 = j+k+1 by omega]
    dsimp only [P,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply]
    rw [H.layer_eq s,add_sub_cancel,u a b z]
  rw [old t (by omega),p.bracket a b (by omega)]

end SymbolLoss

end QINilpotent.PaperII
