module

public import QINilpotent.PaperII.SymbolTestHighest.Translate

/-! A nonzero character solution degenerates to a highest one. Both the horizontal character and the coefficient can be complex initially. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L}
open NormedSpace
variable {X : V →L[ℝ] V}
variable {f : Frame H Y μ} {w : Chain L n →ₗ[ℝ] ℂ}
    {ξ : V →ₗ[ℝ] ℂ} {U : Chain L n →ₗ[ℝ] Bundle H} {m : ℝ}

def HighestRow (H : Stratified e D i c) (Y : T) (w : Chain L n →ₗ[ℝ] ℂ) :=
  ∀ X ∈ lowering (fullGroup H.horizontal) Y,
    ∀ B, w (pushChain (extend H (exp X)) n B) = w B

theorem highest_row (g : Generated (fullGroup H.horizontal) Y μ) (d : Line Y μ)
    (cov : Covariant H U) (s : Character ((act H).comp i) U d.axis w)
    (h : Single H μ δ w) (a : MinimalLoss H d U δ) (f : Frame H Y μ) :
    HighestRow H Y w := by
  intro X r B
  induction B using pure_induction f with
  | zero => simp
  | add A B h k => rw [map_add,map_add,h,k,map_add]
  | mul t B h => rw [map_smul,map_smul,h,map_smul]
  | base j κ C b =>
    have u : Tendsto (fun t => w (pushChain (extend H (exp (turn Y.val X t))) n C))
        atTop (𝓝 (w C)) := by
      have l := ((continuous_measure w C).comp (extend_cont H)).tendsto 1
      rw [Function.comp_apply,extend_one] at l
      exact l.comp (contract_exp r)
    rcases lt_trichotomy (κ Y) (δ Y) with e|e|e
    · have p := cov.character s (principal_sub _ (g.closed.exp_principal (raising_le _ _ r)))
      have m : (d.axis.comp (exp X).toLinearMap) d.x = 1 := by
        change d.axis (exp X d.x) = 1
        rw [Line.axis_apply,d.fixed g r,d.unit,Complex.ofReal_one]
      have t : w C = 0 := of_not_not fun z => e.ne (congrArg (fun δ => δ Y) (h b z))
      rw [t]
      exact of_not_not fun z => e.not_ge (a _ ⟨_,_,p,m,j,C,b,z⟩)
    · apply tendsto_nhds_unique _ u
      have v : (fun t => w (pushChain (extend H (exp (turn Y.val X t))) n C)) =
          fun _ => w (pushChain (extend H (exp X)) n C) := by
        funext t
        simpa only [e,sub_self,mul_zero,Real.exp_zero,one_smul] using (measured_turn g f h r b t).symm
      rw [v]
      exact tendsto_const_nhds
    · have z : w C = 0 := of_not_not fun v => e.ne (congrArg (fun δ => δ Y) (h b v).symm)
      have t := (Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg
        (sub_neg.mpr e))).smul u
      simp only [Function.comp_def,id_eq,← measured_turn g f h r b,zero_smul] at t
      rw [z]
      exact tendsto_nhds_unique tendsto_const_nhds t

theorem highest (g : Generated (fullGroup H.horizontal) Y μ) (d : Line Y μ)
    (cov : Covariant H U) (s : Character ((act H).comp i) U ξ w)
    (z : ξ ≠ 0) (v : w ≠ 0) (f : Frame H Y μ) :
    ∃ δ b, Character ((act H).comp i) U d.axis b ∧ b ≠ 0 ∧ Single H μ δ b ∧ HighestRow H Y b := by
  obtain ⟨ξ',w',p,t,m⟩ := normalise g d cov s z v
  obtain ⟨δ,k⟩ := supported_nonempty f m
  have r : (Candidates H d U).Nonempty := ⟨δ,ξ',w',p,t,k⟩
  obtain ⟨θ,⟨ξ₁,w₁,a,c,j⟩,l⟩ := (finite_candidates d).exists_minimalFor (fun κ => κ Y) _ r
  have b : MinimalLoss H d U θ :=
    fun κ q => le_of_not_gt fun h => h.not_ge (l q h.le)
  obtain ⟨w₂,q,x,o⟩ := first_limit g cov a c j b f
  obtain ⟨σ,w₃,y,u,h,e⟩ := second_limit g cov q x o f
  exact ⟨σ,w₃,y,u,h,highest_row g d cov y h e f⟩

end SymbolTest

end QINilpotent.PaperII
