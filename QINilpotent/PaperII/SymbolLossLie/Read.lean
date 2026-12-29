module

public import QINilpotent.PaperII.SymbolLossRelation.Peak

/-! Testing two-chains against brackets in a finite-dimensional Lie algebra. -/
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

omit [FiniteDimensional ℝ W] in
theorem bilinear_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : L →ₗ[ℝ] L →ₗ[ℝ] E) : Continuous (fun v : Fin 2 → L => b (v 0) (v 1)) := by
  let c : L →L[ℝ] L →L[ℝ] E :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp b).toContinuousLinearMap
  exact (c.continuous.comp (continuous_apply 0)).clm_apply (continuous_apply 1)

noncomputable def bracketForm (F : L →ₗ[ℝ] W) (l : Dual ℝ W) : Form L 2 where
  toFun v := l ⁅F (v 0), F (v 1)⁆
  map_update_add' v j x y := by fin_cases j <;> simp [add_lie,lie_add]
  map_update_smul' v j t x := by fin_cases j <;> simp [smul_lie,lie_smul]
  map_eq_zero_of_eq' v j k h e := by
    have q : v 0 = v 1 := by
      fin_cases j <;> fin_cases k <;> first | exact h | exact h.symm | exact (e rfl).elim
    rw [q,lie_self,map_zero]
  cont := bilinear_continuous (LinearMap.mk₂ ℝ (fun x y => l ⁅F x,F y⁆)
    (by intros; rw [map_add,add_lie,map_add]) (by intros; rw [map_smul,smul_lie,map_smul])
    (by intros; rw [map_add,lie_add,map_add]) (by intros; rw [map_smul,lie_smul,map_smul]))

noncomputable def forms (F : L →ₗ[ℝ] W) : Dual ℝ W →ₗ[ℝ] Form L 2 where
  toFun := bracketForm F
  map_add' _ _ := ContinuousAlternatingMap.ext fun _ => rfl
  map_smul' _ _ := ContinuousAlternatingMap.ext fun _ => rfl

noncomputable def read (F : L →ₗ[ℝ] W) : Chain L 2 →ₗ[ℝ] W :=
  (Module.evalEquiv ℝ W).symm.toLinearMap.comp ({
    toFun C := C.toLinearMap.comp (forms F)
    map_add' _ _ := LinearMap.ext fun _ => rfl
    map_smul' _ _ := LinearMap.ext fun _ => rfl } : Chain L 2 →ₗ[ℝ] Dual ℝ (Dual ℝ W))

theorem read_apply (F : L →ₗ[ℝ] W) (B : Chain L 2) (l : Dual ℝ W) :
    l (read F B) = B (bracketForm F l) :=
  LinearMap.congr_fun ((Module.evalEquiv ℝ W).apply_symm_apply
    (B.toLinearMap.comp (forms F))) l

theorem read_pair (F : L →ₗ[ℝ] W) (x y : L) : read F (pair x y) = ⁅F x,F y⁆ :=
  (Module.evalEquiv ℝ W).injective (LinearMap.ext fun l => read_apply F _ l)

structure Approx (H : Stratified e D i c) (f : V →ₗ[ℝ] W) (q : ℕ) (F : L →ₗ[ℝ] W) : Prop where
  first : ∀ v, F (i v) = f v
  bracket : ∀ ⦃j x k y⦄, x ∈ stratum e i j → y ∈ stratum e i k →
    j+1+(k+1) < q → F (e.ad x y) = ⁅F x,F y⁆

end SymbolLoss

end QINilpotent.PaperII
