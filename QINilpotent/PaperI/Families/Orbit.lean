module

public import QINilpotent.PaperI.Families.Directions

/-! The largest part of the direction space stable under a given adjoint operator. -/
@[expose] public section
namespace QINilpotent.PaperI.Families
open Module Set
open Filter Topology
open scoped ContDiff Pointwise

variable {I J G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    (C : CentralFiltration e c)
variable {S : Subgroup G} {x y : L}

noncomputable def core (e : ExpChart G L) (S : Subgroup G) (x : L) : Submodule ℝ L where
  carrier := {y | ∀ n : ℕ, (e.ad x ^ n) y ∈ e.directions S}
  zero_mem' := fun _ => by rw [map_zero]; exact Submodule.zero_mem _
  add_mem' := fun ha hb n => by rw [map_add]; exact Submodule.add_mem _ (ha n) (hb n)
  smul_mem' := fun c a ha n => by rw [map_smul]; exact Submodule.smul_mem _ c (ha n)

theorem core_le : core e S x ≤ e.directions S := by
  intro z hz
  have hh : (e.ad x ^ 0) z ∈ e.directions S := hz 0
  rw [pow_zero] at hh
  exact hh

theorem core_stable (h : y ∈ core e S x) : e.ad x y ∈ core e S x := by
  intro n
  have hh : (e.ad x ^ (n+1)) y ∈ e.directions S := h (n+1)
  rw [pow_succ] at hh
  exact hh

include C in
theorem core_closed [FiniteDimensional ℝ L] : e.closedUnder (core e S x) := by
  suffices h : ∀ n : ℕ, ∀ u ∈ core e S x, ∀ v ∈ core e S x,
      (e.ad x ^ n) (e.ad u v) ∈ e.directions S from fun u hu v hv n => h n u hu v hv
  intro n
  induction n with
  | zero =>
    intro u hu v hv
    rw [pow_zero]
    exact ExpChart.ad_directions C.smooth (core_le hu) (core_le hv)
  | succ n ih =>
    intro u hu v hv
    rw [pow_succ]
    change (e.ad x ^ n) (e.ad x (e.ad u v)) ∈ _
    rw [ExpChart.ad_leibniz C.smooth,map_add]
    exact Submodule.add_mem _ (ih _ (core_stable hu) _ hv) (ih _ hu _ (core_stable hv))

include C in
theorem core_lower [FiniteDimensional ℝ L] {a b : L}
    (ha : a ∈ Submodule.span ℝ {x} ⊔ core e S x)
    (hb : b ∈ Submodule.span ℝ {x} ⊔ core e S x) : e.ad a b ∈ core e S x := by
  obtain ⟨_,hs,v,hv,rfl⟩ := Submodule.mem_sup.mp ha
  obtain ⟨_,ht,w,hw,rfl⟩ := Submodule.mem_sup.mp hb
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hs
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp ht
  rw [map_add e.ad,map_smul e.ad]
  change s • e.ad x (t • x + w) + e.ad v (t • x + w) ∈ _
  rw [map_add,map_smul,ExpChart.ad_self C.smooth,smul_zero,zero_add,
    map_add,map_smul,ExpChart.ad_skew C.smooth v x]
  exact Submodule.add_mem _ (Submodule.smul_mem _ s (core_stable hw))
    (Submodule.add_mem _ (Submodule.smul_mem _ t (Submodule.neg_mem _ (core_stable hv)))
      (core_closed C hv hw))

end QINilpotent.PaperI.Families
