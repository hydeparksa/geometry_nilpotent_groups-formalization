module

public import QINilpotent.PaperI.AuditHypotheses.Distance

/-! Paper I §1. A fixed map is a quasi-isometry for the chosen
distances precisely when it is one for any given pair of left
invariant Riemannian distances. -/
@[expose] public section
namespace QINilpotent.PaperI.Main
open Scaling Bundle Manifold
open scoped ContDiff Manifold

private theorem QuasiIsometryFor.change {G H : Type*} {f : G → H}
    {d d' : G → G → ℝ} {r r' : H → H → ℝ} {U V : ℝ}
    (h : QuasiIsometryFor d r f) (u : 1 ≤ U) (v : 1 ≤ V)
    (a : ∀ x y, d x y ≤ U * d' x y) (b : ∀ x y, d' x y ≤ U * d x y)
    (s : ∀ x y, r x y ≤ V * r' x y) (t : ∀ x y, r' x y ≤ V * r x y) :
    QuasiIsometryFor d' r' f := by
  obtain ⟨⟨R,z,e⟩,K,c,k,w,p⟩ := h
  have lu := zero_le_one.trans u
  have lv := zero_le_one.trans v
  have lk := zero_le_one.trans k
  have m := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le v k) u
  refine ⟨⟨V*R,mul_nonneg lv z,fun y => ?_⟩,V*K*U,V*c,m,mul_nonneg lv w,fun x y => ⟨?_,?_⟩⟩
  · obtain ⟨x,g⟩ := e y
    exact ⟨x,(t _ _).trans (mul_le_mul_of_nonneg_left g lv)⟩
  · rw [sub_le_iff_le_add,inv_mul_le_iff₀ (one_pos.trans_le m)]
    have l := (inv_mul_le_iff₀ (one_pos.trans_le k)).mp (sub_le_iff_le_add.mp (p x y).1)
    have h₁ := le_mul_of_one_le_left w v
    have h₂ : c ≤ V * (V*c) := h₁.trans (le_mul_of_one_le_left (mul_nonneg lv w) v)
    calc
      _ ≤ U * d x y := b _ _
      _ ≤ U * (K * (r (f x) (f y) + c)) := mul_le_mul_of_nonneg_left l lu
      _ ≤ U * (K * (V * r' (f x) (f y) + V * (V*c))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (s _ _) h₂) lk) lu
      _ = _ := by ring
  · calc
      _ ≤ V * r (f x) (f y) := t _ _
      _ ≤ V * (K * d x y + c) := mul_le_mul_of_nonneg_left (p x y).2 lv
      _ ≤ V * (K * (U * d' x y) + c) := mul_le_mul_of_nonneg_left
        (add_le_add_left (mul_le_mul_of_nonneg_left (a _ _) lk) _) lv
      _ = _ := by ring

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G H : Type*} [Group G] [MetricSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    [Group H] [MetricSpace H] [ChartedSpace F H] [LieGroup 𝓘(ℝ,F) ∞ H]
    [SimplyConnectedSpace G] [SimplyConnectedSpace H]
    [Group.IsNilpotent G] [Group.IsNilpotent H]
    [IsIsometricSMul G G] [IsIsometricSMul H H]
    [RiemannianBundle (fun x : G => TangentSpace 𝓘(ℝ,E) x)] [IsRiemannianManifold 𝓘(ℝ,E) G]
    [RiemannianBundle (fun x : H => TangentSpace 𝓘(ℝ,F) x)] [IsRiemannianManifold 𝓘(ℝ,F) H]
    [IsContinuousRiemannianBundle E (fun x : G => TangentSpace 𝓘(ℝ,E) x)]
    [IsContinuousRiemannianBundle F (fun x : H => TangentSpace 𝓘(ℝ,F) x)]

theorem quasi_chosen_iff (f : G → H) :
    QuasiIsometryFor (chosenDistance E G) (chosenDistance F H) f ↔
      ∃ K c, QuasiIsometry K c f := by
  obtain ⟨U,u,p⟩ := compare_chosen E G
  obtain ⟨V,v,q⟩ := compare_chosen F H
  have a := fun x y => (p x y).2
  have b := fun x y => (inv_mul_le_iff₀ (one_pos.trans_le u)).mp (p x y).1
  have s := fun x y => (q x y).2
  have t := fun x y => (inv_mul_le_iff₀ (one_pos.trans_le v)).mp (q x y).1
  exact Iff.trans ⟨fun h => h.change u v a b s t,fun h => h.change u v b a t s⟩ (quasi_iff f)

end QINilpotent.PaperI.Main
