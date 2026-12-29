module

public import QINilpotent.PaperI.ListBand.Order

/-! A finite family of smoothing operators, with a common support in the
unit coordinates and geometric control under shorter translations. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x y z : Hilbert μ} {u v : ℤ → Hilbert μ} {s : Finset ℤ}
variable {ρ C M R : ℝ} {d : ℤ}
    {T U A : ℤ → Hilbert μ →L[ℝ] Hilbert μ}
variable {G : Type*} [Group G] {K : Set G}
    {S : ℤ → Action G (Hilbert μ)} {P : ∀ i, Spatial (S i)}

theorem scalarOrder : IsOrderedModule ℝ (Hilbert μ) := by
  apply IsOrderedModule.of_smul_nonneg
  intro a ha z hz
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [Lp.coeFn_smul a z,(Lp.coeFn_nonneg z).mpr hz] with ω e k
  rw [e,Pi.smul_apply,smul_eq_mul]
  exact mul_nonneg ha k

attribute [scoped instance] scalarOrder

structure Band (P : ∀ i, Spatial (S i)) (K : Set G)
    (T A : ℤ → Hilbert μ →L[ℝ] Hilbert μ) (R ρ : ℝ) : Prop where
  size : 0 ≤ R
  ratio : 0 ≤ ρ
  small : ρ < 1
  moments : ∀ j (x : Hilbert μ), HasMoments μ (x : Ω → ℝ) → HasMoments μ (T j x : Ω → ℝ)
  restrict : ∀ {i} {B L : Set Ω}, NullMeasurableSet L μ → ∀ hB : NullMeasurableSet B μ,
    (∀ g ∈ K, ∀ᵐ ω ∂μ, ω ∈ L → (P i).shift g ω ∈ B) →
    ∀ x, ∀ᵐ ω ∂μ, ω ∈ L → T i x ω = T i (onEvent hB x) ω
  move : ∀ {i j : ℤ}, i ≤ j → ∀ g ∈ K, ∀ x,
    |T j x - (S i).T g (T j x)| ≤ (R * decay ρ i j) • (S i).T g (A j |x|)

namespace Band

variable (b : Band P K T A R ρ) (av : Averages A M C d)

include b av

theorem point {i j : ℤ} (ij : i ≤ j) {g : G} (hg : g ∈ K)
    (hx : |x| ≤ y) :
    ∀ᵐ ω ∂μ, |T j x ω - T j x ((P i).shift g ω)| ≤
      R * decay ρ i j * A j y ((P i).shift g ω) := by
  let c := R * decay ρ i j
  have hc : 0 ≤ c := mul_nonneg b.size (decay_nonneg b.ratio _ _)
  have he : |T j x - (S i).T g (T j x)| ≤ c • (S i).T g (A j y) :=
    (b.move ij g hg x).trans (smul_le_smul_of_nonneg_left ((P i).mono _ (av.mono _ hx)) hc)
  filter_upwards [(Lp.coeFn_le _ _).mpr he,Lp.coeFn_abs (T j x - (S i).T g (T j x)),
    Lp.coeFn_sub (T j x) ((S i).T g (T j x)),Lp.coeFn_smul c ((S i).T g (A j y)),
    (P i).apply g (T j x),(P i).apply g (A j y)] with ω e a d k m n
  rw [a,d,Pi.sub_apply,m,k,Pi.smul_apply,n] at e
  exact e

theorem tail_change (q : Shape) (hu : ∀ j ∈ s, |u j| ≤ x)
    {i : ℤ} {g : G} (hg : g ∈ K) :
    ∀ᵐ ω ∂μ, q.field (Shape.tail s i) (fun j => T j (u j)) ω ≤
      q.maximal s (fun j => T j (u j)) ((P i).shift g ω) +
      (R * total ρ) * peakField s (fun j => A j x) ((P i).shift g ω) := by
  have all (j : ℤ) (hj : j ∈ Shape.tail s i) :=
    b.point av (Finset.mem_filter.mp hj).2 hg (hu j (Finset.mem_filter.mp hj).1)
  filter_upwards [(ae_ball_iff (Shape.tail s i).countable_toSet).mpr all] with ω ho
  let v (k : ℤ) := T k (u k) ((P i).shift g ω)
  let Z := peakField s (fun j => A j x) ((P i).shift g ω)
  have nz : 0 ≤ Z := peakField_nonneg _ _ _
  apply (q.diff_le (Shape.tail s i) (fun j => T j (u j) ω) v).trans
  refine add_le_add ?_ ?_
  · by_cases hi : (Shape.tail s i).Nonempty
    · let j := (Shape.tail s i).min' hi
      have hj := Finset.mem_filter.mp ((Shape.tail s i).min'_mem hi)
      have eq : Shape.tail s i = Shape.tail s j := by
        ext k
        constructor
        · intro hk
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,
            (Shape.tail s i).min'_le _ hk⟩
        · intro hk
          obtain ⟨sk,jk⟩ := Finset.mem_filter.mp hk
          exact Finset.mem_filter.mpr ⟨sk,hj.2.trans jk⟩
      rw [eq]
      exact le_peak (fun k => q.read (Shape.tail s k) v) hj.1
    · apply (q.le_total _ _).trans
      rw [Finset.not_nonempty_iff_eq_empty.mp hi,Finset.sum_empty]
      exact q.trunc_nonneg _ _
  · calc
      _ ≤ ∑ j ∈ Shape.tail s i, R * decay ρ i j * Z := by
        refine Finset.sum_le_sum fun j hj => (ho j hj).trans ?_
        exact mul_le_mul_of_nonneg_left (le_peak (fun k => A k x ((P i).shift g ω))
          (Finset.mem_filter.mp hj).1) (mul_nonneg b.size (decay_nonneg b.ratio _ _))
      _ ≤ _ := by
        rw [← Finset.sum_mul,← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (decay_sum b.ratio b.small _ _) b.size) nz

end Band

end QINilpotent.PaperI.Transfer
