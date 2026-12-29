module

public import QINilpotent.PaperI.BallCoordinates.Negligible

/-! Equivalence of sublinear word length and convergence to zero in scaled coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c}

namespace Split
variable (P : Split C)
variable [FiniteDimensional ℝ L]
variable {B : Set G}
variable {I : Type*} {l : Filter I} {n : I → ℕ} {u : I → G}

theorem vanish (hb : IsCompact B) (hn : Tendsto n l atTop) (hu : Negligible l n B u) :
    Tendsto (fun i => P.normal (n i) (u i)) l (𝓝 0) := by
  obtain ⟨R,hR⟩ := P.ball_bound hb
  intro U hU
  obtain ⟨k,hk⟩ := (P.shrink (isCompact_closedBall (0 : L) R) hU).exists
  change ∀ᶠ i in l, P.normal (n i) (u i) ∈ U
  filter_upwards [hu k,hn.eventually (eventually_ge_atTop k)] with i hi ei
  have hh := hk (P.normal (n i-k) (u i))
    (by simpa only [Metric.mem_closedBall,dist_zero_right] using hR _ _ hi)
  rwa [← P.normal_add,Nat.add_sub_of_le ei] at hh

theorem vanishing_iff (hb : IsCompact B) (one : B ∈ 𝓝 (1 : G)) (hn : Tendsto n l atTop) :
    Tendsto (fun i => P.normal (n i) (u i)) l (𝓝 0) ↔ Negligible l n B u :=
  ⟨P.negligible one hn,P.vanish hb hn⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem Negligible.of_bounded (one : 1 ∈ B) (hn : Tendsto n l atTop) {K : ℕ}
    (hu : ∀ᶠ i in l, u i ∈ B^K) : Negligible l n B u := by
  intro k
  have large := (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp (index_sub hn k)
  filter_upwards [hu,large.eventually (eventually_ge_atTop K)] with i hi h
  exact Set.pow_subset_pow_right one h hi

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem Negligible.transfer {H : Type*} [Group H] {D : Set H} {v : I → H}
    (hu : Negligible l n B u) (one : 1 ∈ D) (hn : Tendsto n l atTop) {K : ℕ}
    (h : ∀ᶠ i in l, ∀ r : ℕ, u i ∈ B^r → v i ∈ D^(K*(r+1))) : Negligible l n D v := by
  obtain ⟨j,hj⟩ := large_power (K*2)
  intro k
  filter_upwards [hu (k+j),h,hn.eventually (eventually_ge_atTop (k+j))] with i hi hv ei
  let r := n i-(k+j)
  have he : K*(2^r+1) ≤ 2^(n i-k) := by
    calc
      _ ≤ K*(2*2^r) := Nat.mul_le_mul_left _ (by
        have hpos : (0 : ℕ) < 2^r := by positivity
        omega)
      _ ≤ 2^j * 2^r := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hj
      _ = _ := by rw [← pow_add,show j+r = n i-k by unfold r; omega]
  exact Set.pow_subset_pow_right one he (hv _ hi)

end Split

end QINilpotent.PaperI.Scaling
