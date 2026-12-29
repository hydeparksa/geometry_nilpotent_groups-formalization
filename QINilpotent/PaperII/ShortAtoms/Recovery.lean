module

public import QINilpotent.PaperII.ShortRows.Theorem

/-! Interpolation in the remaining coordinates sees even points whose unweighted signed count is zero. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Area Crossing Graph Stratified
variable {G L V : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [LocallyCompactSpace G] {B : G ≃ G}
    {J K : ℝ≥0} {F : G → G} {C : ℝ}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [FiniteDimensional ℝ V]
    {T : ℂ →L[ℝ] V} {u z : ℂ} {n k : ℕ} {m r : G → ℂ}
variable {ι : Type*} {a : ι → G → ℂ} {p : ι → Prop} {b f g : G → ℂ}
    {y x : G} {h : AreaMap H μ F univ}
variable {κ : Type*} {c₀ : κ → G → ℂ}

omit [FiniteDimensional ℝ L] [IsIsometricSMul G G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem recover_atom (m : (preimages F univ y).Finite) (v : F x = y) (t : signed e D F x ≠ 0)
    (q : ∀ z, F z = y → Level c₀ (fun _ => True) z x → z = x)
    (a : ι → G → ℂ) (p : ι → Prop) :
    ∃ l : List κ, aggregate e D F (mon c₀ l) a p x y ≠ 0 := by
  by_contra! h
  have b : MomentsOn e D F (mask a p x) c₀ (fun _ => True) (fun _ => y) 0 0 0 := by
    intro l _
    change mass e D F (fun z => mask a p x z * mon c₀ l z) y = 0
    simpa only [aggregate,mul_comm (mask a p x _)] using h l
  have d : aggregate e D F (mask a p x) c₀ (fun _ => True) x y = 0 :=
    b.at_level (fun _ _ => m) x
  let : Fintype (preimages F univ y) := m.fintype
  let z : preimages F univ y := ⟨x,mem_univ _,v⟩
  simp only [aggregate,mass,fibreSum,Area.total,tsum_fintype] at d
  rw [Finset.sum_eq_single z] at d
  · simp only [z,mask_eq (Level.refl _ _ _),one_mul,smul_eq_zero,
      Crossing.sign_zero,one_ne_zero,or_false] at d
    exact t d
  · intro w _ u
    have r : ¬Level c₀ (fun _ => True) w.val x :=
      fun j => u (Subtype.ext (q w.val w.property.2 j))
    rw [mask_ne r,mul_zero,smul_zero]
  · simp

theorem TriangularRows.stationary [Countable ι] [Countable κ] {r : ι → ℕ}
    (d : TriangularRows H μ F T a r)
    (q : ∀ x z, F z = F x → Level c₀ (fun _ => True) z x → z = x)
    (u : ∀ l : List κ, ∃ n, Readings μ e i D F T n (mon c₀ l) a (fun _ => True)) :
    ∀ᵐ y ∂μ, ∀ x, F x = y → ∀ j, jets H F T a j x = 0 := by
  choose n h using u
  filter_upwards [d.area.finite,d.area.avoid d.area.regular,
    ae_all_iff.mpr fun l => (h l).silent d.area d.flat d.splits d.lip] with y m v t x hx j
  obtain ⟨l,w⟩ := recover_atom m hx (v _ (mem_univ _) hx)
    (c₀ := c₀) (fun z r => q x z (r.trans hx.symm)) a (fun _ => True)
  exact t l x hx w j trivial

end QINilpotent.PaperII.Short
