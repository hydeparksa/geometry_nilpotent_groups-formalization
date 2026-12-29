module

public import QINilpotent.PaperII.Carnot.CommonIdeal

/-! The two coordinate quotients used in red:shift. The kernels in
exponential coordinates are the central second layer plus the tail
starting in weight three or four respectively. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)

noncomputable def centralSecond (e : ExpChart G L) (i : V →ₗ[ℝ] L) : Submodule ℝ L where
  carrier := {x | x ∈ stratum e i 1 ∧ ∀ y, e.ad y x = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,h⟩ ⟨hy,k⟩
    exact ⟨Submodule.add_mem _ hx hy,fun z => by rw [map_add,h,k,add_zero]⟩
  smul_mem' := by
    rintro r x ⟨hx,h⟩
    exact ⟨Submodule.smul_mem _ r hx,fun z => by rw [map_smul,h,smul_zero]⟩

namespace Stratified

theorem first_zero (x : L) : H.first x = 0 ↔ x ∈ filtration e i 1 := by
  constructor
  · intro hx
    have h := H.tail_mem (H.base x)
    rwa [← H.incl_first,hx,map_zero,sub_zero] at h
  · intro hx
    apply H.injective
    rw [H.incl_first,H.layer_vanish hx (by decide),map_zero]

variable [FiniteDimensional ℝ V]

theorem second_zero (x : L) : H.second x = 0 ↔ H.layer 1 x ∈ centralSecond e i := by
  constructor
  · intro hx
    exact ⟨H.layer_mem _ _,H.central_of_horizontal (fun a =>
      show H.second x a = 0 by rw [hx]; rfl)⟩
  · intro hx
    exact ContinuousLinearMap.ext fun v => hx.2 (i v)

theorem pair_zero (x : L) : H.first x = 0 ∧ H.second x = 0 ↔
    x ∈ centralSecond e i ⊔ filtration e i 2 := by
  rw [H.first_zero,H.second_zero]
  constructor
  · rintro ⟨hx,h⟩
    exact Submodule.mem_sup.mpr ⟨_,h,_,H.tail_mem hx,add_sub_cancel _ _⟩
  · intro hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add,H.layer_vanish hb (by decide),H.layer_eq ha.1,add_zero]
    exact ⟨Submodule.add_mem _ (stratum_le_filtration le_rfl ha.1)
      (filtration_antitone (by decide : 1 ≤ 2) hb),ha⟩

theorem triple_zero (x : L) : H.first x = 0 ∧ H.second x = 0 ∧ H.layer 2 x = 0 ↔
    x ∈ centralSecond e i ⊔ filtration e i 3 := by
  rw [← and_assoc,H.pair_zero]
  constructor
  · rintro ⟨hx,h⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add,H.layer_zero (by decide : 1 ≠ 2) ha.1,zero_add] at h
    have tail := H.tail_mem hb
    rw [h,sub_zero] at tail
    exact Submodule.mem_sup.mpr ⟨a,ha,b,tail,rfl⟩
  · intro hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add,H.layer_zero (by decide : 1 ≠ 2) ha.1,H.layer_vanish hb (by decide),add_zero]
    exact ⟨Submodule.mem_sup.mpr ⟨a,ha,b,filtration_antitone (by decide : 2 ≤ 3) hb,rfl⟩,rfl⟩

variable [FiniteDimensional ℝ L]

theorem quotient₂ (x y : G) : H.truncation.second.q x = H.truncation.second.q y ↔
    e.exp.symm x - e.exp.symm y ∈ centralSecond e i ⊔ filtration e i 2 := by
  rw [← H.pair_zero,map_sub,map_sub,sub_eq_zero,sub_eq_zero]
  have h := coordinate_eq H.truncation.congr₂ x y
  simp only [Truncation.pair,Prod.mk.injEq] at h
  exact h

theorem quotient₃ (x y : G) : H.truncation.third.q x = H.truncation.third.q y ↔
    e.exp.symm x - e.exp.symm y ∈ centralSecond e i ⊔ filtration e i 3 := by
  rw [← H.triple_zero,map_sub,map_sub,map_sub,sub_eq_zero,sub_eq_zero,sub_eq_zero]
  have h := coordinate_eq H.truncation.congr₃ x y
  simp only [Truncation.triple,Prod.mk.injEq] at h
  exact h

end Stratified
end QINilpotent.PaperII
