module

public import QINilpotent.PaperII.Adapted.Extension
public import QINilpotent.PaperII.Adapted.Stabiliser

/-! The full horizontal automorphism group is exactly the stabiliser
of the relation space. The tensor construction works with the actual
bracket and requires no embedding theorem for free Lie algebras. -/
@[expose] public section
namespace QINilpotent.PaperII.Adapted
open Module Filter Topology Set Metric
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {ρ : Action V W} {q : W →ₗ[ℝ] L}

open Variation
open scoped TensorProduct

variable (H : Stratified e D i c)

include H in
theorem Words.surjective (h : Words e i c ρ q) : Function.Surjective q := by
  apply LinearMap.range_eq_top.mp
  rw [← H.total]
  apply le_antisymm
  · rw [H.total]; exact le_top
  · apply iSup_le
    intro j
    rcases le_total j c with hj|hj
    · exact h.covers _ hj
    · rw [H.higher_zero hj]; exact bot_le

include H in
theorem Words.lift (h : Words e i c ρ q) {a : V →L[ℝ] V} {A : L →ₗ[ℝ] L}
    (m : ∀ x, A (q x) = q (ρ.act a x)) : Lift e i a A := by
  obtain ⟨f,b⟩ := h.reads a A m
  refine ⟨f,fun v y => ?_⟩
  induction y using H.layer_induction with
  | zero => simp
  | add y z u w => rw [map_add,map_add,u,w,map_add,map_add]
  | mem j y hy =>
    rcases lt_or_ge j c with hj|hj
    · exact b j hj v y hy
    · rw [H.higher_zero hj,Submodule.mem_bot] at hy
      simp [hy]

theorem Words.descend {a : V →L[ℝ] V} (h : ∀ x ∈ LinearMap.ker q, ρ.act a x ∈ LinearMap.ker q)
    {r : L →ₗ[ℝ] W} (hr : q.comp r = LinearMap.id) (x : W) :
    q (ρ.act a (r (q x))) = q (ρ.act a x) := by
  have k := h (r (q x) - x) (by
    rw [LinearMap.mem_ker,map_sub,← LinearMap.comp_apply,hr,LinearMap.id_apply,sub_self])
  rwa [LinearMap.mem_ker,map_sub,map_sub,sub_eq_zero] at k

variable [FiniteDimensional ℝ L]

theorem Words.stabilises (h : Words e i c ρ q) (a : V ≃ₗ[ℝ] V) :
    a ∈ fullGroup H.horizontal ↔ ∀ x ∈ LinearMap.ker q,
      ρ.act (operator a) x ∈ LinearMap.ker q := by
  constructor
  · rintro ⟨u,hu,f⟩ x hx
    let A := e.logHom e u.toMonoidHom hu.cont
    have l (v) : A (i v) = i (operator a v) :=
      H.log_lift (a := a.toLinearMap) hu.cont f v
    have d := h.maps (operator a) A.toLinearMap l (fun v y => by
      change A (e.ad (i v) y) = e.ad (i (operator a v)) (A y)
      have k := ExpChart.logHom_ad H.smooth H.smooth u.toMonoidHom hu.cont (i v) y
      exact k.trans (by rw [← l])) x
    rw [LinearMap.mem_ker,← d,LinearMap.mem_ker.mp hx,map_zero]
  · intro s
    obtain ⟨r,hr⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (h.surjective H))
    let A := q.comp ((ρ.act (operator a)).toLinearMap.comp r)
    have l := h.lift H (A := A) (a := operator a) (Words.descend s hr)
    exact (l.realise H).mem H

theorem scalar_blocks : Scalars (fullGroup H.horizontal) := by
  intro t ht
  let a : V ≃ₗ[ℝ] V := LinearEquiv.smulOfUnit (Units.mk0 t ht.ne')
  refine ⟨a,⟨D.δ t,⟨D.continuous ht,D.symm_continuous ht,?_⟩,fun v => H.scale ht v⟩,rfl⟩
  intro r hr x
  rw [H.generates.multiply ht hr,H.generates.multiply hr ht,mul_comm]

theorem adapted (hi : Irreducible (fullGroup H.horizontal)) :
    ∃ g : V ≃ₗ[ℝ] V, PolarGroup (conjugate (fullGroup H.horizontal) g) := by
  obtain ⟨W,ng,ip,fd,ρ,q,h⟩ := words_exist e i c
  exact stabiliser ρ (LinearMap.ker q) (scalar_blocks H) hi (h.stabilises H)

end QINilpotent.PaperII.Adapted
