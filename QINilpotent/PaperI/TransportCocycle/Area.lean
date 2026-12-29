module

public import QINilpotent.PaperI.TransportCocycle.Finite

/-! Differentiate the exact covariance. The ambient derivative of the approximate primitive is never required. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)} {J : Subgroup G} [J.Normal]
    {X Y : L} (P : Spatial S) (strong : S.Strong) (law : smoothLaw e)
variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {x y z : Values U (Hilbert μ)} {B : U →ₗ[ℝ] Dual ℝ U}
    {u v : ℕ → Values U (Hilbert μ)} {cost : Dual ℝ U → ℝ → Prop}
variable [FiniteDimensional ℝ U] {r : Coeff e U} {R : Parallel e r.rows}
    {F : L →ₗ[ℝ] Values U (Hilbert μ)}
    {D : Submodule ℝ L}

namespace InnerData

variable (h : InnerData R S F J D)
include h

open Detection
variable {T : Triple U ℝ} {A : Submodule ℝ U}
    {area : A →ₗ[ℝ] D →ₗ[ℝ] Hilbert μ}
    (hT : Compatible T r.r) (stable : Stable r.r A)
    (win : ∀ Y ∈ D, Windows e S Y (F Y) (costOf e S J F) u)
    (short : ∀ i ∈ A, T.T i ∈ shortPairs (costOf e S J F))
    (lim : IsArea S J T F u area)

include P strong law hT stable win short lim

theorem differential (ideal : e.ideal D) (X : L) (i : A) (Y : D) :
    S.HasD e X (area i Y)
      (area ⟨r.r X i, stable X _ i.property⟩ Y +
      area i ⟨e.ad X Y, ideal X Y.property⟩ +
      (2:ℝ) • Q S J (bi (T.T i) (F X) (F Y))) := by
  let g (t : ℝ) := e.exp (t • X)
  let j (t : ℝ) : A := ⟨motion R (g t) i, motion_mem R stable i.property X t⟩
  let Z (t : ℝ) : D := ⟨e.Ad (g t) Y,h.ad_mem _ Y.property⟩
  let z (t : ℝ) := R.forward strong F (g t)
  let y (t : ℝ) := rot S (g t) (motion R (g t)) (F Y)
  let B (t : ℝ) := T.T (j t)
  have eg : g 0 = 1 := by simp only [g,zero_smul,e.zero]
  have ej : j 0 = i := Subtype.ext (by change motion R (g 0) _ = _; rw [eg,motion_one])
  have eZ : Z 0 = Y := Subtype.ext (by change e.Ad (g 0) _ = _; rw [eg,e.Ad_one])
  have ez : z 0 = 0 := by
    apply LinearMap.ext
    intro l
    change R.c F S (g 0) l = 0
    rw [eg,R.zero]
  have ey : y 0 = F Y := by
    apply LinearMap.ext
    intro l
    dsimp only [y]
    rw [eg,rot_apply,motion_row,inv_one,map_one R.T,one_apply_eq_self,S.one]
  have dj : Speed j ⟨r.r X i, stable X _ i.property⟩ 0 := by
    have d := motion_speed R X i 0
    rw [zero_smul,e.zero,motion_one] at d
    exact d.subspace (fun t => (j t).property) _
  have dZ : Speed Z ⟨e.ad X Y, ideal X Y.property⟩ 0 := by
    have d := Speed.test (ExpChart.Ad_deriv law X Y 0)
    rw [zero_smul,e.zero,e.Ad_one] at d
    exact d.subspace (fun t => (Z t).property) _
  have du := dj.bilinear dZ area
  rw [ej,eZ] at du
  have cb (p : U) (l : Dual ℝ (Dual ℝ U)) : Continuous (fun t => l (B t p)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (motion_speed R X i t (l.comp (T.T.flip p))).continuousAt
  have dz : ∀ l, HasDerivAt (fun t => fourth (z t l)) (fourth (F X l)) 0 :=
    forward_fourth P strong R h.good X
  have cg : Continuous g := e.exp.continuous.comp (continuous_id.smul continuous_const)
  have cy : Varies4 y := varies4_rot P strong R (h.good Y) cg
  have ca : Varies4 (fun t => F (Z t)) :=
    varies4_linear h.good (adjoint_cont law X Y)
  have a := (Q S J).hasFDerivAt.comp_hasDerivAt 0
    (bi_derivative dz ez (fun t => h.good (Z t)) ca cb)
  have b := (Q S J).hasFDerivAt.comp_hasDerivAt 0
    (bi_derivative (g := y) dz ez (fun t => (h.good Y).rot P _ _) cy cb)
  rw [eZ] at a
  rw [ey] at b
  unfold Action.HasD
  have fe (t : ℝ) : S.T (g t) (area i Y) = area (j t) (Z t) +
      Q S J (bi (B t) (z t) (F (Z t))) + Q S J (bi (B t) (z t) (y t)) :=
    h.finite P strong law hT stable win short lim X i Y t
  change HasDerivAt (fun t => S.T (g t) _) _ _
  simp_rw [fe]
  have eB : B 0 = T.T i := by dsimp only [B]; rw [ej]
  rw [two_smul,← add_assoc,← eB]
  exact (du.fun_add a).fun_add b

end InnerData

end QINilpotent.PaperI.Transport
