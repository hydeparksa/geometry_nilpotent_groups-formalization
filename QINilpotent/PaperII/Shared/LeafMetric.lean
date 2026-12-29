module

public import QINilpotent.PaperII.Shared.CoordinateQuotients

/-! Paper II §2, immediately before red:normal. An intrinsic homogeneous
distance on the horizontal leaf is comparable with the restriction of
the ambient distance. Only its values from the identity are needed. -/
@[expose] public section
namespace QINilpotent.PaperII
open Filter Topology NNReal

variable {G L V Z Q H : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    [Group Q] [Group H] [TopologicalSpace H]
    {S : SecondLayer P Q Z} {C : ThirdLayer S H}
    {A : G →* G} {B : G ≃ G} {u : G} {b : ℝ → G} {j : ℕ} {K J : ℝ≥0}

open Metric
variable [IsTopologicalGroup G] {E U : Submodule ℝ V}

theorem Horizontal.scale_H (P : Horizontal e D V) (E : Submodule ℝ V)
    (r : ℝ) (hr : 0 < r) : ∀ x ∈ P.H E, D.δ r x ∈ P.H E := by
  let S := (P.lines E).generators
  let N := P.H E
  have cl : IsClosed (N : Set G) := (Subgroup.closure S).isClosed_topologicalClosure
  have core : S ⊆ (N.comap (D.δ r).toMonoidHom : Set G) :=
    fun _ hx => (Subgroup.closure S).le_topologicalClosure
      (Subgroup.subset_closure ((P.lines E).scale_mem hx hr))
  exact fun _ hx => (Subgroup.closure S).topologicalClosure_minimal
    ((Subgroup.closure_le _).mpr core) (cl.preimage (D.continuous hr)) hx

/-- ρ is the intrinsic distance from 1. Its values off the leaf play no role. -/
structure LeafGauge (P : Horizontal e D V) (E : Submodule ℝ V) where
  ρ : G → ℝ
  cont : ContinuousOn ρ (P.H E : Set G)
  pos : ∀ x ∈ P.H E, x ≠ 1 → 0 < ρ x
  zero : ρ 1 = 0
  scale : ∀ r : ℝ, 0 < r → ∀ g ∈ P.H E, ρ (D.δ r g) = r * ρ g

namespace LeafGauge
variable (d : LeafGauge P E)

def bounded (F : P.H E → P.H E) : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∀ x y, d.ρ ((F x).val⁻¹ * (F y).val) ≤ k * d.ρ (x.val⁻¹ * y.val)

variable [LocallyCompactSpace G]

theorem comparable :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ g ∈ P.H E,
      a * dist g 1 ≤ d.ρ g ∧ d.ρ g ≤ b * dist g 1 := by
  let S := {g : G | g ∈ P.H E ∧ dist g 1 = 1}
  have cl : IsClosed (P.H E : Set G) := (Subgroup.closure _).isClosed_topologicalClosure
  have compact : IsCompact S := by
    apply (compact_ball_one D 1).of_isClosed_subset
    · exact cl.inter (isClosed_eq (continuous_id.dist continuous_const) continuous_const)
    · exact fun _ h => mem_closedBall.mpr h.2.le
  have c := d.cont.mono (show S ⊆ (P.H E : Set G) from fun _ h => h.1)
  have p (g : G) (hg : g ∈ S) : 0 < d.ρ g := by
    apply d.pos g hg.1
    intro e
    simpa [e] using hg.2
  obtain ⟨a,ha,lo⟩ := compact.exists_forall_le' c p
  obtain ⟨C,hi⟩ := compact.exists_bound_of_continuousOn c
  refine ⟨a,max 1 C,ha,zero_lt_one.trans_le (le_max_left _ _),fun g hg => ?_⟩
  by_cases e : g = 1
  · simp [e,d.zero]
  have hp := dist_pos.mpr e
  let y := D.δ (dist g 1)⁻¹ g
  have hy : y ∈ S := by
    refine ⟨P.scale_H E _ (inv_pos.mpr hp) g hg,?_⟩
    have eq := D.scale (inv_pos.mpr hp) g 1
    rwa [map_one,inv_mul_cancel₀ hp.ne'] at eq
  have L := lo y hy
  have H := (le_abs_self _).trans ((hi y hy).trans (le_max_right (1 : ℝ) C))
  have eq : d.ρ y = (dist g 1)⁻¹ * d.ρ g := d.scale _ (inv_pos.mpr hp) g hg
  rw [eq,le_inv_mul_iff₀ hp,mul_comm] at L
  rw [eq,inv_mul_le_iff₀ hp,mul_comm] at H
  exact ⟨L,H⟩

variable [IsIsometricSMul G G]

theorem bounded_of_lip {F : P.H E → P.H E} (hf : LipschitzWith K F) : d.bounded F := by
  obtain ⟨a,b,ha,hb,bd⟩ := d.comparable
  refine ⟨b*((K : ℝ)+1) / a,by positivity,fun x y => ?_⟩
  have comp (u v : P.H E) :
      a * dist u v ≤ d.ρ (u.val⁻¹ * v.val) ∧ d.ρ (u.val⁻¹ * v.val) ≤ b * dist u v := by
    have h := bd _ ((P.H E).mul_mem ((P.H E).inv_mem u.property) v.property)
    rwa [← dist_mul_left u.val (u.val⁻¹*v.val),mul_inv_cancel_left,mul_one,dist_comm] at h
  refine (comp _ _).2.trans ?_
  have h := (hf.dist_le_mul x y).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)
  refine (mul_le_mul_of_nonneg_left h hb.le).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (comp x y).1 (by positivity))
  rw [← mul_assoc,← mul_assoc,div_mul_cancel₀ _ ha.ne']

variable [FiniteDimensional ℝ V]

def affine (U : Submodule ℝ V) : Prop :=
  ∀ F : P.H E ≃ P.H E, d.bounded F → d.bounded F.symm →
    ∃ A : E →ₗ[ℝ] V ⧸ U, ∀ h,
      U.mkQL (P.p (F h).val) = U.mkQL (P.p (F 1).val) + A (leafProjection P E h)

theorem affine_ambient (h : d.affine U) : affineLeaf P E U :=
  fun F _ _ hf hi => h F (d.bounded_of_lip hf) (d.bounded_of_lip hi)

end LeafGauge
end QINilpotent.PaperII
