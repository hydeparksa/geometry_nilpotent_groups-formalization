module

public import QINilpotent.PaperI.MovingInput.Log

/-! The principal symbol of a homomorphism on a homogeneous layer is determined by its values on the first layer. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
variable {X W V : Type*} [Group X] [MetricSpace X] [IsTopologicalGroup X] [IsIsometricSMul X X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {a : ExpChart X W} {i : V →ₗ[ℝ] W} {δ : Dilations X} {n : ℕ}
    (S : Stratified a δ i n)

variable {ρ : X →* G} (hc : Continuous ρ)
attribute [local instance] gradedMetric graded_left
variable {β : V →ₗ[ℝ] Q.Layer 0} {γ : X →* Q.Point}
    (hg : Flow.Graded Q.chart (Q.Layer 0).subtype a i γ β)
variable (Φ : Identification P Q)
    (mark : ∀ v, Φ.map (P.pr 0 (e.exp.symm (ρ (S.horizontal.lift v)))) = (β v).val)

theorem ad_map (x y : L) :
    Φ.map (P.chart.ad x y) = Q.chart.ad (Φ.map x) (Φ.map y) := by
  have he (z : L) : P.chart.logHom Q.chart Φ.hom Φ.graded_hom.cont z = Φ.map z := rfl
  simpa only [he] using ExpChart.logHom_ad P.smooth Q.smooth Φ.hom Φ.graded_hom.cont x y

include hc hg mark in
omit [FiniteDimensional ℝ V] [IsIsometricSMul X X] in
theorem symbol {k : ℕ} {x : W} (hx : x ∈ stratum a i k) :
    a.logHom e ρ hc x ∈ series C k ∧
    Φ.map (P.pr k (a.logHom e ρ hc x)) = a.logHom Q.chart γ hg.cont x := by
  induction k generalizing x with
  | zero =>
    rw [stratum] at hx
    obtain ⟨v,rfl⟩ := hx
    rw [hg.log]
    exact ⟨Submodule.mem_top,mark v⟩
  | succ k ih =>
    rw [stratum] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v,y,hy,rfl⟩ := hx
      obtain ⟨h,hh⟩ := ih hy
      rw [ExpChart.logHom_ad S.smooth C.smooth,ExpChart.logHom_ad S.smooth Q.smooth,hg.log]
      refine ⟨(intrinsic C).lower _ h,?_⟩
      have g := P.ad_symbol
        (show a.logHom e ρ hc (i v) ∈ series C 0 from Submodule.mem_top) h
      rw [zero_add] at g
      have hv : Φ.map (P.pr 0 (a.logHom e ρ hc (i v))) = (β v).val := mark v
      rw [← g,ad_map,hv,hh]
      rfl
    | zero => simp
    | add x y _ _ u v =>
      simp only [map_add,u.2,v.2]
      exact ⟨Submodule.add_mem _ u.1 v.1,trivial⟩
    | smul t x _ u =>
      simp only [map_smul,u.2]
      exact ⟨Submodule.smul_mem _ t u.1,trivial⟩

include hc hg mark in
omit [FiniteDimensional ℝ V] [IsIsometricSMul X X] in
theorem next_series {k : ℕ} {x : W} (hx : x ∈ stratum a i k)
    (zero : a.logHom Q.chart γ hg.cont x = 0) : a.logHom e ρ hc x ∈ series C (k+1) := by
  obtain ⟨h,h'⟩ := symbol P Q S hc hg Φ mark hx
  rw [P.mem_iff]
  intro j hj
  rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with rfl|lt
  · exact Φ.map.injective ((h'.trans zero).trans (map_zero _).symm)
  · exact P.kill lt h

end QINilpotent.PaperI.Moving
