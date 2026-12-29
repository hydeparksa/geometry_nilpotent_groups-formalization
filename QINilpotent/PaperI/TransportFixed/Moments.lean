module

public import QINilpotent.PaperI.TransportFixed.Projection

/-! Moment vectors and centred projections. The constants stay polynomial under products because the exponent only doubles. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

variable {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] {S : Action G (Hilbert μ)} {J : Subgroup G} [J.Normal]
    {x y : Hilbert μ}

def Good (x : Hilbert μ) : Prop := PolyMoments μ x

namespace Good

theorem poly (h : Good x) : PolyMoments μ x := h

theorem all (h : Good x) : All x := h.poly.all

theorem bound (h : Good x) : Bound (fun p => size p x) x := Bound.of_poly h

theorem add (h : Good x) (k : Good y) : Good (x+y) :=
  (h.bound.add k.bound).poly (h.poly.allowance.add k.poly.allowance)

theorem sub (h : Good x) (k : Good y) : Good (x-y) :=
  (h.bound.sub k.bound).poly (h.poly.allowance.add k.poly.allowance)

theorem smul (h : Good x) (r : ℝ) : Good (r • x) :=
  (h.bound.smul r).poly (h.poly.allowance.scale (abs_nonneg _))

theorem zero : Good (0 : Hilbert μ) := Bound.zero.poly (.const _ le_rfl)

theorem product (h : Good x) (k : Good y) : Good (Areas.product x y) :=
  (h.bound.product k.bound).poly (holder h.poly.allowance k.poly.allowance)

theorem sum {ι : Type*} (s : Finset ι) {x : ι → Hilbert μ}
    (h : ∀ i ∈ s, Good (x i)) : Good (∑ i ∈ s, x i) :=
  Finset.sum_induction x _ (fun _ _ => add) zero h

theorem shift (h : Good x) (P : Spatial S) (g : G) : Good (S.T g x) :=
  (h.poly.shift (P.mp g)).congr (P.apply g _).symm

variable [IsProbabilityMeasure μ]

theorem q (h : Good x) (P : Spatial S) (J : Subgroup G) [J.Normal] : Good (Q S J x) :=
  q_poly P J h

theorem centred (h : Good x) (P : Spatial S) : Good (off S x) := by
  rw [off,Space.proj_perp]
  exact h.sub (h.q P _)

end Good

theorem q_centred (J : Subgroup G) [J.Normal] (h : x ∈ (Space.fixed S ⊤).Wᗮ) :
    Q S J x ∈ (Space.fixed S ⊤).Wᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  intro y hy
  rw [Q,← Space.symm,(Space.fixed S J).eq (show y ∈ (Space.fixed S J).W from
    fun g _ => hy g (Subgroup.mem_top g))]
  exact (Submodule.mem_orthogonal _ _).mp h _ hy

theorem off_eq (h : x ∈ (Space.fixed S ⊤).Wᗮ) : off S x = x :=
  (Space.fixed S ⊤).perp.eq h

theorem off_kill (h : ∀ g, S.T g x = x) : off S x = 0 := by
  rw [off,Space.proj_perp,q_fixed (J := ⊤) (fun g _ => h g),sub_self]

theorem off_fluct [IsProbabilityMeasure μ] (hs : Stationary S)
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (p : Values U (Hilbert μ)) (l : Dual ℝ U) :
    off S (Q S J (fluct p l)) = off S (Q S J (p l)) := by
  rw [fluct_apply,LinearMap.sub_apply,simple_apply,map_sub,map_smul,map_sub,map_smul,
    off_kill (x := Q S J (ones μ)) (fun g => by rw [← q_comm,hs.fixed]),smul_zero,sub_zero]

end QINilpotent.PaperI.Transport
