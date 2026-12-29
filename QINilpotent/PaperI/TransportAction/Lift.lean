module

public import QINilpotent.PaperI.TransportAction.Rows
public import QINilpotent.PaperI.TransportFixed.Moments
public import QINilpotent.PaperI.CutTwist.Constant

/-! A nilpotent derivative on a skew graph is zero. This removes the kernel of the reading map without choosing a lift. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

open scoped TensorProduct
open Detection

universe u

variable {Ω L : Type u} {G U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [AddCommGroup U] [Module ℝ U] {e : ExpChart G L} {c : ℕ}
    (C : CentralFiltration e c) {S : Action G (Hilbert μ)}
    {r : L → Module.End ℝ U} {T : Triple U ℝ} {M : L →ₗ[ℝ] U}
    {A : Submodule ℝ U} {D : Submodule ℝ L}
    (stable : Stable r A) (ideal : e.ideal D) (h : Compatible T r)
    (mark : ∀ X, ∀ Y ∈ D, M (e.ad X Y) = r X (M Y))
    {F : L →ₗ[ℝ] Values U (Hilbert μ)}
    {w : A →ₗ[ℝ] D →ₗ[ℝ] Hilbert μ}

omit [IsTopologicalGroup G] in
theorem nil_derivative {V : Type*} [AddCommGroup V] [Module ℝ V]
    {N : Module.End ℝ V} {W : V →ₗ[ℝ] Hilbert μ} {X : L} {K : Submodule ℝ V}
    (nil : IsNilpotent N) (pres : ∀ v ∈ K, N v ∈ K)
    (d : ∀ v ∈ K, S.HasD e X (W v) (W (N v))) (v : V) (hv : v ∈ K) :
    S.HasD e X (W v) 0 := by
  obtain ⟨k,hk⟩ := nil
  have ht : (N^k) v = 0 := by rw [hk]; rfl
  clear hk
  induction k generalizing v with
  | zero =>
    rw [pow_zero,one_apply_eq_self] at ht
    rw [ht,map_zero]
    exact .zero _
  | succ k ih =>
    rw [pow_succ,mul_apply_eq_comp] at ht
    have b := d v hv
    have c := b.skew (ih _ (pres _ hv) ht)
    rw [inner_zero_right,neg_zero] at c
    rwa [inner_self_eq_zero.mp c] at b

structure Twisted (e : ExpChart G L) (S : Action G (Hilbert μ)) (T : Triple U ℝ)
    (M : L →ₗ[ℝ] U) (F : L →ₗ[ℝ] Values U (Hilbert μ))
    (stable : Stable r A) (ideal : e.ideal D) (w : A →ₗ[ℝ] D →ₗ[ℝ] Hilbert μ) : Prop where
  good : ∀ i Y, Good (w i Y)
  centred : ∀ i Y, off S (w i Y) = w i Y
  derivative : ∀ X (i : A) (Y : D), S.HasD e X (w i Y)
    (w ⟨r X i, stable X _ i.property⟩ Y + w i ⟨e.ad X Y, ideal X Y.property⟩ +
      F X (T.T i (M Y)))

namespace Twisted

variable {stable ideal} (b : Twisted e S T M F stable ideal w)
include b

theorem lift (t : A ⊗[ℝ] D) :
    Good (TensorProduct.lift w t) ∧ off S (TensorProduct.lift w t) = TensorProduct.lift w t ∧
    ∀ X, S.HasD e X (TensorProduct.lift w t)
      (TensorProduct.lift w (act stable ideal X t) + F X (target T M A D t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul i Y =>
    refine ⟨b.good _ _,b.centred _ _,fun X => ?_⟩
    rw [act_pure,map_add]
    exact b.derivative X i Y
  | add s t hs ht =>
    rw [map_add]
    refine ⟨hs.1.add ht.1,by rw [map_add,hs.2.1,ht.2.1],fun X => ?_⟩
    rw [map_add,map_add,map_add,map_add,add_add_add_comm]
    exact (hs.2.2 X).add (ht.2.2 X)

include C h mark in
theorem kills {t : A ⊗[ℝ] D} (ht : target T M A D t = 0) : TensorProduct.lift w t = 0 := by
  have eq : ∀ g, S.T g (TensorProduct.lift w t) = TensorProduct.lift w t := by
    refine Action.fixed_of_zero (e := e) fun X =>
      nil_derivative (K := LinearMap.ker (target T M A D)) (act_nil C stable ideal h X)
        ?_ ?_ t ht
    · intro u hu
      rw [LinearMap.mem_ker,target_act stable ideal h mark,LinearMap.mem_ker.mp hu,
        LinearMap.zero_comp,neg_zero]
    · intro u hu
      simpa only [LinearMap.mem_ker.mp hu,map_zero,add_zero] using (b.lift u).2.2 X
  exact (b.lift t).2.1.symm.trans (off_kill eq)

include C h mark in
theorem primitive {l : Dual ℝ U} (hl : l ∈ LinearMap.range (target T M A D))
    (fixed : ∀ X, l.comp (r X) = 0) :
    ∃ x : Hilbert μ, Good x ∧ ∀ X, S.HasD e X x (F X l) := by
  obtain ⟨t,rfl⟩ := hl
  refine ⟨_,(b.lift t).1,fun X => ?_⟩
  have z : target T M A D (act stable ideal X t) = 0 := by
    rw [target_act stable ideal h mark,fixed,neg_zero]
  simpa only [b.kills C h mark z,zero_add] using (b.lift t).2.2 X

end Twisted

end QINilpotent.PaperI.Transport
