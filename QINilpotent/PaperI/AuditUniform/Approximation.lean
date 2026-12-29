module

public import QINilpotent.PaperI.AuditUniform.Jets

/-! Approximate every test in a bounded family by a short sum of tests from that family, matching all sampled derivatives. This preserves the moment conditions exactly. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Uniform
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open Metric
open scoped ContDiff

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {b m : ℕ} {A B : ℝ} {K : Set L} {φ : Kernel e}
variable [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {ν : Measure L} [Measure.IsAddHaarMeasure ν] {h : ℕ}

structure Pool (ν : Measure L) (K : Set L) (m b h : ℕ) (A B : ℝ) (φ : Kernel e) : Prop where
  support : Supported K φ
  moments : Cancels ν m φ
  high : SmallTest (b+h) A φ
  low : SmallTest b B φ

theorem combination {r : ℕ} (a : Fin r → Kernel e)
    (all : ∀ i, Pool ν K m b h A B (a i)) {z : Fin r → ℝ} (hz : ∀ i, |z i| ≤ 2)
    (s : Finset (Fin r)) :
    Supported K (∑ i ∈ s, z i • a i) ∧ Cancels ν m (∑ i ∈ s, z i • a i) ∧
      SmallTest (b+h) (2 * s.card * A) (∑ i ∈ s, z i • a i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Finset.card_empty,Nat.cast_zero,mul_zero,zero_mul]
    exact ⟨Supported.zero K,Cancels.zero _ _,SmallTest.zero _ le_rfl⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    obtain ⟨u,t,v⟩ := ih
    refine ⟨((all i).support.smul _).add u,((all i).moments.smul _).add t,
      ((((all i).high.smul _).add v).mono le_rfl ?_)⟩
    linarith [mul_le_mul_of_nonneg_right (hz i) (all i).high.nonneg]

theorem approximation (e : ExpChart G L) {δ R : ℝ} (hd : 0 < δ) (hr : 0 < R)
    (bound : ∀ x ∈ K, ‖x‖ ≤ R) (pos : 0 ≤ A) (B : ℝ) (m b h : ℕ) :
    ∃ r : ℕ, (r : ℝ) ≤ ((δ+R)/δ)^finrank ℝ L * finrank ℝ (Jet L (b+h)) ∧
      ∃ a : Fin r → Kernel e, (∀ i, Pool ν K m b h A B (a i)) ∧
      ∀ φ : Kernel e, Pool ν K m b h A B φ →
        ∃ z : Fin r → ℝ, (∀ i, |z i| ≤ 2) ∧
        let ψ := φ - ∑ i, z i • a i
        let C := (1 + 2 * r) * A
        Pool ν K m b h C (C * (δ+δ)^h) ψ := by
  classical
  obtain ⟨S,_,le,cover⟩ := Geometry.parameter_cover (f := id) hd hr bound
  let I := {φ : Kernel e // Pool ν K m b h A B φ}
  have : FiniteDimensional ℝ (Jet L (b+h)) := finite_jet _
  obtain ⟨r,k,a,u⟩ := selection pos (v := fun i : I => jets e S (b+h) i.val)
    (fun i => jets_bound i.property.high S)
  refine ⟨r,?_,fun i => (a i).val,fun i => (a i).property,fun φ p => ?_⟩
  · rw [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul] at k
    exact (Nat.cast_le.mpr k).trans (by rw [Nat.cast_mul]; gcongr)
  obtain ⟨z,hz,eq⟩ := u ⟨φ,p⟩
  obtain ⟨s,t,big⟩ := combination (fun i => (a i).val) (fun i => (a i).property) hz Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at big
  let ψ := φ - ∑ i, z i • (a i).val
  have zero : jets e S (b+h) ψ = 0 := by
    unfold ψ
    rw [map_sub,map_sum]
    simp only [map_smul]
    exact sub_eq_zero.mpr eq.symm
  have hs : Supported K ψ := by
    unfold ψ
    rw [sub_eq_add_neg]
    exact p.support.add s.neg
  have v : SmallTest (b+h) ((1+2*r) * A) ψ := by
    unfold ψ
    rw [sub_eq_add_neg,add_mul,one_mul]
    exact p.high.add big.neg
  exact ⟨z,hz,hs,p.moments.sub t,v,sample (by positivity) cover hs v zero⟩

end QINilpotent.PaperI.Estimates.Uniform
