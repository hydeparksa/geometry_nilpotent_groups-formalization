module

public import QINilpotent.PaperII.ShortUpper.Monomial

/-! Relative velocity has weight zero in its first layer. Bracketing with the displacement preserves this one-step improvement in every layer. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Complex Stratified
variable {G N M V A : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart N M} {D : Dilations N} {j : V →ₗ[ℝ] M} {c : ℕ}
    {Q : Stratified e D j c} {w : G → M} {f g : G → ℂ}
    {n k : ℕ} {a : G → A}
variable [MeasurableSpace G] {μ : Measure G} {X Y : G → M}

def Velocity (Q : Stratified e D j c) (w : G → M) (a : G → A) (μ : Measure G) (X : G → M) :=
  ∀ n : ℕ, ∀ ℓ : M →ₗ[ℝ] ℂ, Expansion Q w a μ n (fun x => ℓ (Q.layer n (X x)))

namespace Velocity

theorem coefficient (v : A → M) : Velocity Q w a μ (fun x => v (a x)) :=
  fun l u => Expansion.coefficient (fun y => u (Q.layer l (v y)))

theorem add (h : Velocity Q w a μ X) (t : Velocity Q w a μ Y) :
    Velocity Q w a μ (fun x => X x + Y x) := by
  intro l u
  simp only [map_add]
  exact (h l u).add (t l u)

theorem sub (h : Velocity Q w a μ X) (t : Velocity Q w a μ Y) :
    Velocity Q w a μ (fun x => X x - Y x) := by
  intro l u
  simp only [map_sub]
  exact (h l u).sub (t l u)

theorem scale (h : Velocity Q w a μ X) (r : ℝ) :
    Velocity Q w a μ (fun x => r • X x) := by
  intro l u
  simp only [map_smul,Complex.real_smul]
  exact (h l u).scale r

theorem sum {ι : Type*} (s : Finset ι) {U : ι → G → M}
    (h : ∀ i ∈ s, Velocity Q w a μ (U i)) :
    Velocity Q w a μ (fun y => ∑ i ∈ s, U i y) := by
  intro l u
  simp only [_root_.map_sum]
  exact Expansion.sum s fun i m => h i m l u

theorem ad_sum {ι : Type*} (s : Finset ι) (f : ι → M) (y : M) :
    e.ad (∑ i ∈ s, f i) y = ∑ i ∈ s, e.ad (f i) y := by
  rw [_root_.map_sum]
  exact _root_.map_sum (ContinuousLinearMap.apply ℝ M y) (fun i => e.ad (f i)) s

variable [FiniteDimensional ℝ M]

theorem component (h : Velocity Q w a μ X) (m k : ℕ) (u : M →ₗ[ℝ] ℂ) :
    Expansion Q w a μ (m+1+k)
      (fun x => u (e.ad (Q.layer m (w x)) (Q.layer k (X x)))) := by
  let v := finBasis ℝ M
  let L (i) := ofRealCLM.toLinearMap.comp (v.coord i)
  let R (i) := u.comp (e.ad (v i)).toLinearMap
  have eq (x) : u (e.ad (Q.layer m (w x)) (Q.layer k (X x))) =
      ∑ i, letter Q w m (L i) x * R i (Q.layer k (X x)) := by
    conv_lhs => rw [← v.sum_repr (Q.layer m (w x)),ad_sum,_root_.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul e.ad,smul_apply,map_smul,Complex.real_smul]
    rfl
  simp_rw [eq]
  exact Expansion.sum _ fun i _ =>
    (Expansion.of_upper (Upper.single Q w m (L i))).mul (h k (R i))

theorem bracket (h : Velocity Q w a μ X) :
    Velocity Q w a μ (fun x => e.ad (w x) (X x)) := by
  intro n u
  have eq (x) : u (Q.layer n (e.ad (w x) (X x))) =
      ∑ m ∈ Finset.range c, ∑ k ∈ Finset.range c,
        u (Q.layer n (e.ad (Q.layer m (w x)) (Q.layer k (X x)))) := by
    conv_lhs => rw [← Q.sum_layers (w x),← Q.sum_layers (X x),ad_sum]
    simp only [_root_.map_sum]
  simp_rw [eq]
  refine Expansion.sum _ fun m _ => Expansion.sum _ fun k _ => ?_
  by_cases t : m+k+1 = n
  · have f (x) := Q.layer_eq (Q.ad_mem (Q.layer_mem m (w x)) (Q.layer_mem k (X x)))
    rw [← t]
    simp_rw [f]
    exact (h.component m k u).mono (by omega)
  simp only [Q.layer_zero t (Q.ad_mem (Q.layer_mem m _) (Q.layer_mem k _)),map_zero]
  exact Expansion.const 0

end Velocity

end QINilpotent.PaperII.Short
