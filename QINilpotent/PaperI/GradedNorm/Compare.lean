module

public import QINilpotent.PaperI.GradedNorm.Lower

/-! Uniform word inequalities imply uniform quasi-isometry inequalities for the two coordinate norms. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

open Scaling
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c}
    (P : Split C)
variable {B : Set G} {r : ℝ}
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m}
    (Q : Split D) {T : Set H} {K : ℕ}

def Controls (P : Split C) (Q : Split D) (A : ℝ) (g : G) (h : H) :=
  extent Q h ≤ A * (extent P g + 1)

theorem control (b : B ∈ 𝓝 (1 : G)) (h : IsCompact T) (ho : 1 ∈ T) (K : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (x : G) (y : H),
      (∀ n : ℕ, x ∈ B^n → y ∈ T^(K*(n+1))) → Controls P Q A x y := by
  obtain ⟨a,ha,hh⟩ := extent_lower P b
  obtain ⟨c,hc,hc'⟩ := extent_upper Q h ho
  refine ⟨c * (K * a),by positivity,fun x y hyp => ?_⟩
  obtain ⟨n,hn,le⟩ := hh x
  have he := hc' _ _ (hyp n hn)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at he
  unfold Controls
  rw [mul_assoc,mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg K)) hc.le)

structure Comparison (P : Split C) (Q : Split D) (A J R : ℝ≥0) (f : G → H) : Prop where
  based : f 1 = 1
  upper : ∀ x y, Controls P Q A (x⁻¹*y) ((f x)⁻¹*f y)
  lower : ∀ x y, Controls Q P J ((f x)⁻¹*f y) (x⁻¹*y)
  dense : ∀ z, ∃ x, extent Q (z⁻¹*f x) ≤ R

theorem comparison (b : IsCompact B) (b₁ : B ∈ 𝓝 (1 : G))
    (h : IsCompact T) (h₁ : T ∈ 𝓝 (1 : H)) (K : ℕ) :
    ∃ A J R : ℝ≥0, ∀ f : G → H, WordQI B T K f → Comparison P Q A J R f := by
  obtain ⟨a,ha,hx⟩ := control P Q b₁ h (mem_of_mem_nhds h₁) K
  obtain ⟨j,hj,hy⟩ := control Q P h₁ b (mem_of_mem_nhds b₁) K
  obtain ⟨c,hc,hc'⟩ := extent_upper Q h (mem_of_mem_nhds h₁)
  refine ⟨⟨a,ha⟩,⟨j,hj⟩,⟨c*K,by positivity⟩,fun f hf => ⟨hf.based,
    fun x y => hx _ _ (hf.upper x y),fun x y => hy _ _ (hf.lower x y),?_⟩⟩
  intro z
  obtain ⟨x,he⟩ := hf.onto z
  exact ⟨x,hc' _ _ he⟩

end QINilpotent.PaperI.Geometry
