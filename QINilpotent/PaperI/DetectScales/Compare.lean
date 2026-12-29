module

public import QINilpotent.PaperI.DetectScales.Chord

/-! Applying the box theorem at the identity to a compact ball of possible rescaled inputs. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

open Scaling
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c}
    (P : Split C)
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m}
    (Q : Split D)

attribute [local instance] gradedMetric graded_left
variable {P Q} (Φ : Identification P Q)
    {U : Submodule ℝ (Q.Layer 0)}
    {X W Z : Type*} [Group X] [MetricSpace X] [IsTopologicalGroup X] [IsIsometricSMul X X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {a : ExpChart X W} {i : U →ₗ[ℝ] W} {δ : Dilations X} {n : ℕ}
    {S : Stratified a δ i n} (E : Extension S ((graded Q).stratified.leaf U) Z)
    {ρ : X →* G} (hc : Continuous ρ)
    (mark : ∀ v, Φ.map (P.pr 0 (e.exp.symm (ρ (S.horizontal.lift v)))) = (v.val : Q.Layer 0).val)
    {I : Type*}

attribute [local instance] Submodule.isClosed_of_finiteDimensional homogeneousQuotient isometric_quotient
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Cocycle μ G d} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {q₂ : W →ₗ[ℝ] Y} {π : Q.Layer 0 →ₗ[ℝ] U} {κ ε : ℝ}
variable (A : GoodSets μ (Passing S e (ordinary F (Q.project 0)) ρ U.subtype π q₂ E.third κ ε))
    (reg : UniformFirst e (ordinary F (Q.project 0)))
    {B : Set G} {R : Set H} (b : IsCompact B) (b₁ : B ∈ 𝓝 (1 : G))
    (cpt : IsCompact R) (r₁ : R ∈ 𝓝 (1 : H)) {K : ℕ}
    (qi : ∀ ω, WordQI B R K (originalMap F ω)) (hp : 0 < κ) (he : 0 < ε)
variable
    {ι : Type*} [Fintype ι] (f : Flag.Frame E.stratified.tensor ι)
    {d₀ σ : ℝ} (gap : Gap f d₀) (T : Substitution S)
    (hs : 0 < σ) (hd : σ ≤ d₀) (hk : κ ≤ 1/5) (save : κ*σ < ε/2)
variable {j : ι} (hw : LeastWeight f j)
include T hc reg mark b b₁ cpt r₁ qi hp he gap hs hd hk save hw

theorem GoodSets.compare (v : U) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ᶠ l : ℝ in atTop, ∀ ω ∈ A.good (height l),
      |2 * f.e.coord j (π (ordinary F (Q.project 0) ω (ρ (S.horizontal.lift ((l/2) • v))))) -
        f.e.coord j (π (ordinary F (Q.project 0) ω (ρ (S.horizontal.lift (l • v)))))| ≤
          B₀ * l^(1 - chordGain κ σ) := by
  let W₀ := closedBall (0 : U) (pieceBound f * ‖v‖)
  have hcpt : IsCompact (S.horizontal.lift '' W₀) :=
    (isCompact_closedBall _ _).image (a.exp.continuous.comp
      S.horizontal.incl.continuous_of_finiteDimensional)
  obtain ⟨B',hb,est⟩ := A.pr_boxes Φ E hc mark reg b b₁ cpt r₁ qi hp he
    (isCompact_singleton (x := (1:G))) f gap T hs hd hk save hcpt
  let K' := ‖(f.e.coord j).toContinuousLinearMap‖
  refine ⟨3*K'*B'*(2:ℝ)^σ,by unfold K'; positivity,?_⟩
  filter_upwards [height_large.eventually est,eventually_ge_atTop (1:ℝ)] with l h hl ω hω
  obtain ⟨q,hr,le⟩ := chord_aspect hp hk hs (f.bounds j) hl
  have hid : BaseRange {(1:G)} (height l) 1 :=
    ⟨0,by simp; positivity,by simp⟩
  obtain ⟨L,_,hL⟩ := h ω hω 1 hid q _ hr
  let g (u : U) := π (ordinary F (Q.project 0) ω (ρ (S.horizontal.lift u)))
  have ht := aspect_ge q
  refine (hw.chord ht (zero_lt_one.trans_le hl) v g L
    (b := B' * aspectAt q ^ (-σ)) ?_).trans ?_
  · intro w hw'
    have hw₀ : w ∈ W₀ := by simpa [W₀,mem_closedBall] using hw'
    have h₀ := hL _ (mem_image_of_mem S.horizontal.lift hw₀)
    have e₀ : S.horizontal.p (S.horizontal.lift w) = w := S.horizontal.proj _
    rw [boxAction,T.lift,movedFirst,moved,one_mul,reg.one,sub_zero,e₀] at h₀
    exact h₀
  · have hk' : 0 ≤ K' := by unfold K'; positivity
    change 3*K' * _ * l ≤ _
    exact (show 3*K' * (B' * aspectAt q ^ (-σ)) * l =
        3*K'*B' * (l * aspectAt q^(-σ)) by ring).le.trans
      ((mul_le_mul_of_nonneg_left le (by positivity)).trans_eq (by ring))

end QINilpotent.PaperI.Geometry
