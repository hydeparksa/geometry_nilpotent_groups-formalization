module

public import QINilpotent.PaperI.ForwardConjugation.Source

/-! The forward cocycle on an inner ideal satisfies the comparison inequalities. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {s : Rows e V} (R : Parallel e s)
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Action G (Hilbert μ)} (T : Spatial S) (strong : S.Strong)
    {α : L →ₗ[ℝ] V →ₗ[ℝ] Hilbert μ} (mom : ∀ a v, PolyMoments μ (α a v))
    {p : ℝ≥0∞}
variable (coc : ∀ g k v, R.c α S (g*k) v =
    R.c α S g v + S.T g (R.c α S k (R.T g⁻¹ v))) {D : Subgroup G}
    (triv : ∀ g ∈ D, ∀ v, R.T g v = v)
variable {c k : ℕ} (C : CentralFiltration e c)
    {U : Submodule ℝ L} (m : e.matches D U) (hu : e.ideal U)
    {X Y : L} (hk : c ≤ k) (stop : (-s.s X)^k = 0) (hy : Y ∈ U) (v : V)
variable (hs : ∀ a ∈ U, ∀ v, s.s a v = 0)
    (slow : ∀ a ∈ U, Little (fun t p => size p (R.c α S (e.exp (t • a)) v)))

include R T mom strong coc m hu C hy hs slow

theorem conjugation_comparison (hk : c ≤ k) (stop : (-s.s X)^k = 0) :
    Comparison e D U (fun g p => size p (R.c α S g v)) k (sourceTerm e X Y)
      (fun j t p => size p (R.c α S (e.exp (t • Y)) (rowTerm s X v j))) := by
  have ht : ∀ g ∈ D, ∀ v, R.T g v = v :=
    fun g hg v => R.fixed_log g (hs _ ((m.log g).mpr hg) v)
  have he := fun j => source_mem hu hy X j
  refine ⟨forward_length R T strong mom coc ht v,m,fun j _ => he j,
    fun j _ => inner_power R T strong mom (hs _ (he j)) v,fun j _ => slow _ (he j),
    fun j _ => (inner_power R T strong mom (hs Y hy) (rowTerm s X v j)).linear_cost,?_⟩
  obtain ⟨K,hK,b⟩ := forward_power R T strong mom stop v
  refine ⟨k,_,hK.scale (by norm_num : (0 : ℝ) ≤ 2),?_⟩
  intro i hi t ht' r _ p hp hp'
  rw [source_conj C hk]
  have hh := transported_estimate R T strong mom coc ht hi stop ((m _).mpr (U.smul_mem r hy))
    v (le_trans zero_le_one ht') (le_trans (by norm_num) hp) hp'
  rw [mul_assoc (2:ℝ)]
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left
    (b t ht' t (le_of_eq (abs_of_pos (by linarith))) _ hp hp') (by norm_num)) le_rfl)

theorem conjugation_gain [FiniteDimensional ℝ L] (X : L) :
    RayGain e (fun g p => size p (R.c α S g v)) (e.ad X Y) ∧
    RayGain e (fun g p => size p (R.c α S g (-(s.s X v)))) Y := by
  obtain ⟨n,hn⟩ := (s.nil X).neg
  let k := c+n+2
  have hstop : (-s.s X)^k = 0 := pow_eq_zero_of_le (by unfold k; omega : n ≤ k) hn
  have hc := conjugation_comparison R T strong mom coc C m hu hy v hs slow
    (by unfold k; omega : c ≤ k) hstop
  obtain ⟨a,b⟩ := hc.gains C 1 (by unfold k; omega) (by decide)
  have h₂ := forward_length R T strong mom coc
    (D := D) (fun g hg u => R.fixed_log g (hs _ ((m.log g).mpr hg) u)) (rowTerm s X v 1)
  have hb := h₂.gain m hy (inner_power R T strong mom (hs Y hy) (rowTerm s X v 1)) b
  simpa only [sourceTerm,rowTerm,Nat.factorial_one,Nat.cast_one,inv_one,one_smul,pow_one,
    LinearMap.neg_apply] using And.intro a hb

end QINilpotent.PaperI.Scaling
