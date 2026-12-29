module

public import QINilpotent.PaperII.Carnot.Quotient

/-! Paper II §2 and Paper I §8. For E in the common kernel the
generated ideal is E + [V,E]. Its second summand is central.
In particular projection to the quotient preserves the third layer. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def bracketSpan (e : ExpChart G L) (i : V →ₗ[ℝ] L) (E : Submodule ℝ V) :=
  Submodule.span ℝ {z | ∃ a b, b ∈ E ∧ e.ad (i a) (i b) = z}

theorem bracketSpan_le (e : ExpChart G L) (i : V →ₗ[ℝ] L) (E : Submodule ℝ V) :
    bracketSpan e i E ≤ stratum e i 1 := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b,d,_,rfl⟩
  exact mem_next_stratum b (mem_first_stratum e i d)

namespace Stratified
variable {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) {E : Submodule ℝ V}

include H in
theorem ideal_of_horizontal {N : Submodule ℝ L}
    (step : ∀ a y, y ∈ N → e.ad (i a) y ∈ N) : e.ideal N := by
  let W : Submodule ℝ L := {
    carrier := {x | ∀ y ∈ N, e.ad x y ∈ N}
    zero_mem' := by intro y _; simp
    add_mem' := by
      intro x z hx hz y hy
      rw [map_add,add_apply]
      exact N.add_mem (hx _ hy) (hz _ hy)
    smul_mem' := by
      intro r x hx y hy
      rw [map_smul,smul_apply]
      exact N.smul_mem r (hx _ hy) }
  have top : W = ⊤ := H.eq_top step (by
    intro a x hx y hy
    rw [eq_sub_iff_add_eq.mpr (ExpChart.ad_leibniz H.smooth (i a) x y).symm]
    exact N.sub_mem (step a _ (hx y hy)) (hx _ (step a _ hy)))
  intro x y hy
  have hx : x ∈ W := by rw [top]; exact Submodule.mem_top
  exact hx _ hy

include H in
theorem central_of_horizontal {z : L} (h : ∀ a, e.ad (i a) z = 0) (x : L) : e.ad x z = 0 := by
  let W := (e.ad.flip z).toLinearMap.ker
  have top : W = ⊤ := H.eq_top (fun a => h a) (by
    intro a y hy
    change e.ad y z = 0 at hy
    change e.ad (e.ad (i a) y) z = 0
    rw [eq_sub_iff_add_eq.mpr (ExpChart.ad_leibniz H.smooth _ _ _).symm,hy,h,map_zero,map_zero,
      sub_zero])
  have hx : x ∈ W := by rw [top]; exact Submodule.mem_top
  exact hx

theorem central_bracket (h : E ≤ H.tensor.common) {y : L} (hy : y ∈ bracketSpan e i E)
    (x : L) : e.ad x y = 0 := by
  unfold bracketSpan at hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,b,hb,rfl⟩ := hz
    exact H.central_of_horizontal (fun v => (H.tensor.mem_common.mp (h hb)) v a) x
  | zero => exact map_zero _
  | add y z _ _ a b => rw [map_add,a,b,add_zero]
  | smul r y _ a => rw [map_smul,a,smul_zero]

variable [FiniteDimensional ℝ L]

theorem common_ideal (h : E ≤ H.tensor.common) :
    H.idealSpace E = E.map i ⊔ bracketSpan e i E := by
  have stable : e.ideal (E.map i ⊔ bracketSpan e i E) := by
    apply H.ideal_of_horizontal
    intro a y hy
    obtain ⟨_,⟨b,hb,rfl⟩,z,hz,rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add,H.central_bracket h hz,add_zero]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨a,b,hb,rfl⟩)
  apply le_antisymm (H.idealSpace_le E stable (fun v hv => Submodule.mem_sup_left ⟨v,hv,rfl⟩))
  apply sup_le
  · rintro _ ⟨v,hv,rfl⟩
    exact H.incl_ideal E hv
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,b,hb,rfl⟩
    exact H.generated_ideal E _ (H.incl_ideal E hb)

theorem common_layer (h : E ≤ H.tensor.common) {z : L} (hz : z ∈ H.idealSpace E)
    {j : ℕ} (hj : 2 ≤ j) : H.layer j z = 0 := by
  rw [H.common_ideal h] at hz
  obtain ⟨_,⟨a,ha,rfl⟩,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add,H.layer_zero (by omega : 0 ≠ j) (mem_first_stratum _ _ _),zero_add]
  exact H.layer_zero (by omega : 1 ≠ j) (bracketSpan_le e i E hy)

theorem common_triple (h : E ≤ H.tensor.common) (a b d : V) :
    (H.idealSpace E).mkQ (H.tensor.T a b d) = 0 ↔ H.tensor.T a b d = 0 := by
  constructor
  · intro hm
    have mem : H.tensor.T a b d ∈ stratum e i 2 :=
      mem_next_stratum _ (mem_next_stratum _ (mem_first_stratum _ _ _))
    exact (H.layer_eq mem).symm.trans (H.common_layer h
      ((Submodule.Quotient.mk_eq_zero _).mp hm) le_rfl)
  · intro eq
    rw [eq,map_zero]

end Stratified
end QINilpotent.PaperII
