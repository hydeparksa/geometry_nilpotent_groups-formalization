module

public import QINilpotent.PaperII.ShortWall.Root

/-! A proper image of the transposed operator gives a nonzero direction killing a prescribed bracket functional. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Variation MatrixGroup Orbit Retract Adapted Roots
open QINilpotent.PaperII.Span Strings Diagram Parabolic
open Stratified Admissible Flow
open scoped InnerProduct
open FaceOrbit
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S J : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
variable {R : Type*} [AddCommGroup R] [Module ℝ R] {d : Loss.System (fullGroup H.horizontal) T R}
    {b : R} {A : V →L[ℝ] V} {γ ξ η : T →ₗ[ℝ] ℝ}

omit [FiniteDimensional ℝ L] in
theorem annihilator (e : ExpChart G L) (i : V →ₗ[ℝ] L) (ℓ : L →ₗ[ℝ] ℝ)
    (m : x ∈ E) (n : x ≠ 0) (k : A x = 0) :
    ∃ v ∈ E, v ≠ 0 ∧ ∀ z, ℓ (e.ad (i (E.starProjection ((A†) z))) (i v)) = 0 := by
  let N := E ⊓ (ℝ ∙ x)ᗮ
  have t : N < E := by
    refine lt_of_le_not_ge inf_le_left (fun h => n (inner_self_eq_zero.mp (show ⟪x,x⟫ = 0 from ?_)))
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (h m).2
  have p (z) : E.starProjection ((A†) z) ∈ N := by
    refine ⟨Submodule.starProjection_apply_mem _ _,Submodule.mem_orthogonal_singleton_iff_inner_left.mpr ?_⟩
    rw [Submodule.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr m,
      ContinuousLinearMap.adjoint_inner_left,k,inner_zero_right]
  let F : E →ₗ[ℝ] N →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun v z => ℓ (e.ad (i z.val) (i v.val)))
    (by intros; simp only [Submodule.coe_add,map_add])
    (by intros; simp only [Submodule.coe_smul_of_tower,map_smul])
    (by intros; simp only [Submodule.coe_add,map_add,_root_.add_apply])
    (by intros; simp only [Submodule.coe_smul_of_tower,map_smul,_root_.smul_apply])
  have r : F.ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [finrank_linearMap,finrank_self,mul_one]
    exact Submodule.finrank_lt_finrank_of_lt t
  obtain ⟨v,q,s⟩ := Submodule.exists_mem_ne_zero_of_ne_bot r
  exact ⟨v.val,v.property,fun a => s (Subtype.ext a),fun z =>
    LinearMap.congr_fun (LinearMap.mem_ker.mp q) ⟨_,p z⟩⟩

theorem active_outside (g : Generated M Y μ) (o : Outside M Y J Z)
    (a : γ ∈ positive M Y) (p : 0 < γ Z) (q : γ ∉ active M Y μ) :
    ∃ β ∈ nodes M Y, β ∉ J ∧ β ∉ active M Y μ := by
  by_contra! h
  have f (ξ : T →ₗ[ℝ] ℝ) (m : ξ ∈ AddSubmonoid.closure (nodes M Y)) :
      0 ≤ μ (sharp T ξ) ∧ (μ (sharp T ξ) = 0 → ξ Z = 0) := by
    induction m using AddSubmonoid.closure_induction with
    | mem α r =>
      exact ⟨g.nonneg g.highest r.1,fun e =>
        o.vanish _ (by_contra fun n => (h α r n).2.ne' e)⟩
    | zero => simp
    | add α β _ _ u v =>
      rw [map_add,map_add,LinearMap.add_apply]
      exact ⟨add_nonneg u.1 v.1,fun e => by
        rw [u.2 (by linarith [u.1,v.1]),v.2 (by linarith [u.1,v.1]),zero_add]⟩
  have w := f γ (simple_loss g.toChamber a)
  exact p.ne' (w.2 (w.1.eq_of_not_lt (fun n => q ⟨a,n⟩)).symm)

end QINilpotent.PaperII.Short
