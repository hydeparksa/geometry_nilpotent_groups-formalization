module

public import QINilpotent.PaperI.TransportCocycle.Data

/-! Conjugation on the subgroup gives the exact derivative of an ambient increment in an inner direction. -/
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

omit [FiniteDimensional ℝ L] [IsProbabilityMeasure μ] in
theorem conj (g : G) {k : G} (hk : k ∈ J) (l : Dual ℝ U) :
    R.c F S (g*k*g⁻¹) l + S.T (g*k*g⁻¹) (R.c F S g l) =
      R.c F S g l + S.T g (R.c F S k (R.T g⁻¹ l)) := by
  have hc := h.coc (g*k*g⁻¹) g l
  have hj : g*k*g⁻¹ ∈ J := Subgroup.Normal.conj_mem _ hk g
  rw [h.triv _ (J.inv_mem hj),inv_mul_cancel_right,h.coc g k] at hc
  exact hc.symm

include strong in
omit [FiniteDimensional ℝ L] [IsProbabilityMeasure μ] in
theorem derivative (g : G) {Y : L} (hy : Y ∈ D) (l : Dual ℝ U) :
    S.HasD e (e.Ad g Y) (R.forward strong F g l)
      (rot S g (motion R g) (F Y) l - F (e.Ad g Y) l) := by
  unfold Action.HasD
  have a := (S.T g).hasFDerivAt.comp_hasDerivAt 0 (R.derivative strong F Y (R.T g⁻¹ l))
  have b := (a.const_add (R.c F S g l)).fun_sub (R.derivative strong F (e.Ad g Y) l)
  have he (t : ℝ) : S.T (e.exp (t • e.Ad g Y)) (R.forward strong F g l) =
      (R.c F S g l + S.T g (R.c F S (e.exp (t • Y)) (R.T g⁻¹ l))) -
      R.c F S (e.exp (t • e.Ad g Y)) l := by
    rw [← map_smul,e.exp_Ad,← h.conj g (h.mem hy t) l,add_sub_cancel_left]
    rfl
  simp_rw [he,rot_apply,motion_row]
  exact b

include P strong in
omit [FiniteDimensional ℝ L] in
theorem preserves (g : G) (l : Dual ℝ U) (a : ℝ) (ha : 0 ≤ a)
    (w : costOf e S J F l a) : costOf e S J F (l.comp (motion R g)) a := by
  let f : J →* J := ((MulAut.conj g).toMonoidHom.comp J.subtype).codRestrict J
    (fun x => Subgroup.Normal.conj_mem _ x.property g)
  have fc : Continuous f :=
    ((continuous_const.mul continuous_subtypeVal).mul continuous_const).subtype_mk _
  intro B hB
  obtain ⟨K,hK,b⟩ := w _ (hB.image fc)
  have k := h.forward P strong g l
  refine ⟨_,hK.add (k.poly.allowance.scale (by norm_num : (0:ℝ) ≤ 2)),?_⟩
  intro n hn x hx p hp he
  have hfx : f x ∈ (f '' B)^n := by
    rw [← Set.image_pow]
    exact mem_image_of_mem f hx
  have t := b n hn _ hfx p hp he
  have m : ∀ a v, PolyMoments μ (F a v) := h.good
  have u := conjugate_bound R P strong m h.coc h.triv g x.property l
    (le_trans (by norm_num) hp) he
  rw [h.restrict (show g*x.val*g⁻¹ ∈ J from (f x).property),h.restrict x.property] at u
  have s := (abs_le.mp u).1
  have d : 2 * size p (R.c F S g l) ≤ 2 * size p (R.c F S g l) * (n:ℝ)^a :=
    le_mul_of_one_le_right (mul_nonneg (by norm_num) (positive _ _))
      (Real.one_le_rpow (by exact_mod_cast hn) ha)
  change size p (scalar e S F l (g*x.val*g⁻¹)) ≤ K p * (n:ℝ)^a at t
  change size p (scalar e S F (l.comp (motion R g)) x.val) ≤
    (K p + 2 * size p (R.c F S g l)) * (n:ℝ)^a
  rw [motion_row,add_mul]
  linarith

end InnerData

end QINilpotent.PaperI.Transport
