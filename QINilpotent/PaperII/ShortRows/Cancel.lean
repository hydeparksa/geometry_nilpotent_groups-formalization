module

public import QINilpotent.PaperII.ShortRows.Calculus

/-! Leibniz expansion under the signed sum, with one term for each occurrence of a letter. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Admissible Stratified Graph Area Complex
variable {G L V : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [LocallyCompactSpace G] {B : G ≃ G}
    {J K : ℝ≥0} {F : G → G} {C : ℝ}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [FiniteDimensional ℝ V]
    {T : ℂ →L[ℝ] V} {u z : ℂ} {n k : ℕ} {m r : G → ℂ}
variable {ι : Type*} {a : ι → G → ℂ} {p : ι → Prop} {b f g : G → ℂ}
    {y x : G} {h : AreaMap H μ F univ}

theorem AreaMap.cancel_word (h : AreaMap H μ F univ) (l : List ι)
    (q : ∀ j, LocallyLipschitz (a j)) (b : G → ℂ)
    (r : ∀ u j v, l = u++j::v →
      mass e D F (fun x => b x * mon a (u++v) x * twist H F T (a j) x) =ᵐ[μ] 0) :
    mass e D F (fun x => b x * twist H F T (mon a l) x) =ᵐ[μ] 0 := by
  induction l generalizing b with
  | nil =>
    exact ae_of_all _ fun y => mass_zero fun x _ => by
      rw [show mon a [] = (fun _ => 1) from rfl,twist_const,mul_zero]
  | cons j l ih =>
    have t := ih (fun x => b x * a j x) (by
      intro u i v e
      have m := r (j::u) i v (by simp [e])
      simpa only [List.cons_append,mon_cons,mul_assoc] using m)
    have z := r [] j l rfl
    have d := h.mass_split (b := fun x => b x * twist H F T (mon a (j::l)) x)
      (f := fun x => b x * mon a l x * twist H F T (a j) x)
      (g := fun x => (b x * a j x) * twist H F T (mon a l) x) (by
        filter_upwards [twist_mul H μ F T (q j) (lip_mon q l)] with x k
        rw [show mon a (j::l) = (fun x => a j x * mon a l x) from rfl,k]
        ring)
    exact d.trans (by simpa only [add_zero,List.nil_append] using z.add t)

theorem AreaMap.drop_word (h : AreaMap H μ F univ) (l : List ι)
    (q : ∀ j, LocallyLipschitz (a j)) (b₀ : LocallyLipschitz b)
    (r : ∀ u j v, l = u++j::v →
      mass e D F (fun x => b x * mon a (u++v) x * twist H F T (a j) x) =ᵐ[μ] 0)
    (m : PolynomialWeight μ e i D F T n (fun x => twist H F T b x * mon a l x)) :
    PolynomialWeight μ e i D F T n (twist H F T (fun x => b x * mon a l x)) := by
  have t := h.mass_split (twist_mul H μ F T b₀ (lip_mon q l))
  have g := h.cancel_word l q b r
  have d := t.trans ((EventuallyEq.rfl).add g)
  rw [add_zero] at d
  exact PlanePoly.congr m d.symm

end QINilpotent.PaperII.Short
