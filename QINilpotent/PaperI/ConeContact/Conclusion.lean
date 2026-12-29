module

public import QINilpotent.PaperI.ConeContact.Undo

/-! Paper I §8, le:qual. The full displacement has weight one. Its projection modulo the common kernel descends to the normal quotient by all higher-than-half directions. -/
@[expose] public section
namespace QINilpotent.PaperI.Cones
open Module Set
open PaperII PaperII.Weak PaperII.FiniteType Filter Topology NNReal MeasureTheory Measure

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [IsIsometricSMul G G] {B : G ≃ G} {K J : ℝ≥0}
    {a : V →ₗ[ℝ] V} {o : G} {ι : Type*} [Finite ι] (f : Flag.Frame H.tensor ι)

theorem qualitative_cosets (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (one : B 1 = 1) (h : blockAt H.horizontal B o a) :
    (∀ x, H.horizontal.p (B x) - a (H.horizontal.p x) ∈ f.layer 1) ∧
    ∀ y ∈ H.horizontal.I (aboveHalf f), ∀ x,
      (H.horizontal.p (B (x*y)) - a (H.horizontal.p (x*y))) -
      (H.horizontal.p (B x) - a (H.horizontal.p x)) ∈ H.tensor.common := by
  obtain ⟨C,b,sys,d⟩ := reduction H hf hi h
  obtain ⟨top,inv⟩ := centred_qualitative H f b sys
  let u := fun x => offset H.horizontal C (o⁻¹*x)
  have diff (x y : G) : a (u x - u y) =
      (H.horizontal.p (B x) - a (H.horizontal.p x)) -
      (H.horizontal.p (B y) - a (H.horizontal.p y)) := by
    rw [map_sub]
    unfold u
    rw [d,d,sub_sub_sub_cancel_right]
  constructor
  · intro x
    have m := full_invariant H f hf hi h ((f.layer 1).sub_mem (top (o⁻¹*x)) (top (o⁻¹*1)))
    change a (u x - u 1) ∈ _ at m
    simpa [diff,one,H.horizontal.one] using m
  · intro y m x
    rw [← diff]
    have w : u (x*y) - u x ∈ H.tensor.common := by
      unfold u
      rw [← mul_assoc]
      exact inv y m _
    exact (H.block_common hf hi h).le (Submodule.mem_map_of_mem w)

theorem le_qual (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (one : B 1 = 1) (h : blockAt H.horizontal B o a) :
    (∀ x, H.horizontal.p (B x) - a (H.horizontal.p x) ∈ f.layer 1) ∧
    ∃ g : G ⧸ H.horizontal.I (⨆ s > (1/2 : ℚ), f.layer s) → V ⧸ H.tensor.common, ∀ x : G,
      H.tensor.common.mkQ (H.horizontal.p (B x) - a (H.horizontal.p x)) = g x := by
  obtain ⟨top,inv⟩ := qualitative_cosets H f hf hi one h
  rw [← aboveHalf_eq]
  let I := H.horizontal.I (aboveHalf f)
  let u := fun x => H.horizontal.p (B x) - a (H.horizontal.p x)
  let g := fun x => H.tensor.common.mkQ (u x)
  have eq {x y : G} (m : x⁻¹*y ∈ I) : g x = g y := by
    have a : u y - u x ∈ H.tensor.common := by
      simpa only [u,mul_inv_cancel_left] using inv _ m x
    symm
    rw [← sub_eq_zero]
    unfold g
    rw [← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).mpr a
  exact ⟨top,Quotient.lift g (fun _ _ h => eq (QuotientGroup.eq.mp (Quotient.sound h))),fun _ => rfl⟩

end QINilpotent.PaperI.Cones
