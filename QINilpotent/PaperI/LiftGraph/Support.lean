module

public import QINilpotent.PaperI.MarkSmall.ClassTwo
public import QINilpotent.PaperI.Correction

/-! The ideal condition on fields survives cuts, differences and changes of coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {N J : LieIdeal ℝ H} {p q : Values H (Hilbert μ)}
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

omit [FiniteDimensional ℝ U] in
theorem real_zero : Realises (0 : Values U (Hilbert μ)) (fun _ => 0) := by
  intro f
  simp
  exact Lp.coeFn_zero ℝ 2 μ

theorem Within.mono (hp : Within N p) (h : N ≤ J) : Within J p :=
  Eventually.mono hp fun _ hx => h hx

theorem Within.sub (hp : Within N p) (hq : Within N q) : Within N (p-q) := by
  filter_upwards [hp,hq,(rep_real _).unique ((rep_real p).sub (rep_real q))] with ω hx hy he
  rw [he]
  exact N.sub_mem hx hy

theorem Within.add (hp : Within N p) (hq : Within N q) : Within N (p+q) := by
  filter_upwards [hp,hq,(rep_real _).unique ((rep_real p).add (rep_real q))] with ω hx hy he
  rw [he]
  exact N.add_mem hx hy

theorem within_map {f : U →ₗ[ℝ] H} (hf : ∀ u, f u ∈ N) (v : Values U (Hilbert μ)) :
    Within N (push f v) := by
  filter_upwards [rep_push f v] with ω h
  rw [h]
  exact hf _

theorem Within.cut_mem {G : Type*} [Group G] {S : Action G (Hilbert μ)}
    (hp : Within N p) (M : Space S) : Within N (cut M p) := by
  let k := N.toSubmodule.mkQ
  have he : push k p = 0 := hp.kill (fun x hx =>
    (Submodule.Quotient.mk_eq_zero N.toSubmodule).mpr hx)
  have hc : push k (cut M p) = 0 := by rw [← cut_push,he,map_zero]
  have hr := (rep_real (cut M p)).push k
  rw [hc] at hr
  filter_upwards [hr.unique real_zero] with ω h
  exact (Submodule.Quotient.mk_eq_zero N.toSubmodule).mp h

theorem Within.lower (V : Piece N J U) (hp : Within N p) (he : push V.p p = 0) : Within J p := by
  have hr := (rep_real p).push V.p
  rw [he] at hr
  filter_upwards [hp,hr.unique real_zero] with ω hx hh
  exact (V.zero _ hx).mp hh

end QINilpotent.PaperI.Mark
