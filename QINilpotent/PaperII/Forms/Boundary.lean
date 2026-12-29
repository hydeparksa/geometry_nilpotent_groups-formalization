module

public import QINilpotent.PaperII.Forms.Stokes

/-! Testing a smooth pullback against a cycle gives two boundary
terms. The derivatives land on the source test and the target
function respectively. -/
@[expose] public section
namespace QINilpotent.PaperII.Forms
open Module Filter Topology Weak
open scoped ContDiff
open MeasureTheory Measure Set

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    {n : ℕ}
    [FiniteDimensional ℝ L]
    {α : Form L n} {C : Chain L (n+1)} {F : G → G} {χ η : G → ℝ}

noncomputable def boundary (C : Chain L (n+1)) (α : Form L n)
    (u v : ℝ) (ξ ζ : L →L[ℝ] ℝ) (A : L →L[ℝ] L) :=
  v * C (wedge ξ (α.compContinuousLinearMap A)) +
    u * C ((wedge ζ α).compContinuousLinearMap A)

noncomputable def coefficient (e : ExpChart G L) (C : Chain L (n+1)) (α : Form L n)
    (χ η : G → ℝ) (T : L →L[ℝ] L) (z : G × G × (L →L[ℝ] L)) :=
  boundary C α (χ z.1) (η z.2.1) ((gradient e χ z.1).comp T)
    ((gradient e η z.2.1).comp T) z.2.2

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem coefficient_eq (e : ExpChart G L) (C : Chain L (n+1)) (α : Form L n)
    (χ η : G → ℝ) (T A : L →L[ℝ] L) (x y : G) :
    coefficient e C α χ η T (x,y,A) =
      C (wedge ((η y) • ((gradient e χ x).comp T) +
        (χ x) • (((gradient e η y).comp T).comp A)) (α.compContinuousLinearMap A)) := by
  have add (a b : L →L[ℝ] ℝ) (w : Form L n) : wedge (a+b) w = wedge a w + wedge b w := by
    have eq : (a+b).smulRight w = a.smulRight w + b.smulRight w := by
      ext v
      simp [add_smul]
    simp only [wedge,alt,eq,ContinuousAlternatingMap.alternatizeUncurryFin_add]
  rw [coefficient,boundary,wedge_pull,add,wedge_smul,wedge_smul,map_add,map_smul,map_smul]
  rfl

include H in
theorem smooth_boundary [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    (hC : Cycle e C) (hα : Closed e α) (hF : smoothMap e F)
    (hχ : smooth e χ) (hc : HasCompactSupport χ) (hη : smooth e η) :
    (∫ x, coefficient e C α χ η (ContinuousLinearMap.id ℝ L) (x,F x,jacobian e F x) ∂μ) = 0 := by
  let u := pull e F (fun _ => α)
  let a := fun x => χ x • ((η ∘ F) x • u x)
  have su : smooth e u := pull_smooth H hF (u := fun _ => α) contDiff_const
  have sv : smooth e (fun x => (η ∘ F) x • u x) := ContDiff.smul (compose hη hF) su
  have sa : smooth e a := ContDiff.smul hχ sv
  have ha : HasCompactSupport a := hc.smul_right
  have eq (x : G) : coefficient e C α χ η (ContinuousLinearMap.id ℝ L)
      (x,F x,jacobian e F x) = C (exterior e a x) := by
    unfold a
    have eq : exterior e u x = 0 := congrFun (pull_closed H hF hα) x
    rw [product H hχ sv,product H (compose hη hF) su,eq,smul_zero,zero_add,hF.chain H.smooth hη,
      wedge_smul_right,map_add,map_smul,map_smul,add_comm]
    rw [coefficient,boundary,wedge_pull]
    rfl
  simp_rw [eq]
  exact stokes H μ hC sa ha

end QINilpotent.PaperII.Forms
