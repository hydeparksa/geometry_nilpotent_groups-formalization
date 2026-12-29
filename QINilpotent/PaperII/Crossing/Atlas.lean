module

public import QINilpotent.PaperII.Crossing.Sheet

/-! A disjoint, countable family of compact sheets covers
almost all of the chosen source domain. The degenerate sheets
are kept for the argument excluding exceptional levels. -/
@[expose] public section
namespace QINilpotent.PaperII.Crossing
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Swept

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {x : G} {v : V} {s U W : Set G} {a b f g : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}
    {K : Set G} {r t u : ℝ} {w : G} {C : ℝ≥0}
    {S : Set G} {d ε : ℝ} {τ : G → ℝ}

theorem patch (c : Coordinate H.horizontal v τ) (l : LocallyLipschitz F)
    (j : ∀ᵐ x ∂μ, signed e D F x ≠ 0) (a : Weak.smooth e f) (b : LipschitzWith C f)
    (m : MeasurableSet K) (n : 0 < μ K) :
    ∃ B ⊆ K, IsCompact B ∧ 0 < μ B ∧ Nonempty (Sheet H F f v B) := by
  obtain ⟨A,u,k,p,h⟩ := keep (p := fun x => pansuAt D F x ∧ signed e D F x ≠ 0) m n
    (((H.ae_pansu μ l).and j).mono fun _ q _ => q)
  obtain ⟨U,W,w,S,t,z,r,y⟩ := one_window e l k.measurableSet p h
  obtain ⟨B,hB,kB,pB,d,g,M,mg,q⟩ := constant_sign z.measurableSet r
    (speed_measurable H μ l a v)
  have zB (x) (hx : x ∈ B) := y x (hB hx)
  have trace (x) (hx : x ∈ B) : Trace H.horizontal v F f U x (speed H F f v x) :=
    fun _ => slope H l (h _ (t (hB hx))).1 (h _ (t (hB hx))).2 (zB x hx) a b v
  obtain ⟨D,s,kD,pD,i⟩ : ∃ D ⊆ B, IsCompact D ∧ 0 < μ D ∧
      (d ≠ 0 → InjOn (mixed H.horizontal v τ F f) D) := by
    by_cases hn : d = 0
    · exact ⟨B,Subset.rfl,kB,pB,fun ne => (ne hn).elim⟩
    obtain ⟨D,s,kD,pD,i⟩ := isolated e (c.mixed_cont l.continuous b.continuous) kB pB
      (fun x hx => fibre c l.continuous (zB x hx) w.source (trace x hx)
        (fun e => hn ((q x hx).2.2.symm.trans (sign_zero.mpr e))))
    exact ⟨D,s,kD,pD,fun _ => i⟩
  obtain ⟨d',md,eq⟩ := lift_data kD l.continuous (fun x m => zB x (s m)) mg
  refine ⟨D,s.trans (hB.trans (t.trans u)),kD,pD,⟨⟨U,W,w,kD,fun x m => zB x (s m),
    fun _ m => (h _ (t (hB (s m)))).2,fun x m => trace x (s m),d',md,⟨M,?_⟩,
    fun x m => (eq x m).trans (q x (s m)).1,d,fun x m => (q x (s m)).2.2,
    fun hn => refine_injective c (i hn)⟩⟩⟩
  intro x m
  rw [eq x m]
  exact (q x (s m)).2.1

theorem atlas (c : Coordinate H.horizontal v τ) (l : LocallyLipschitz F)
    (j : ∀ᵐ x ∂μ, signed e D F x ≠ 0) (a : Weak.smooth e f) (b : LipschitzWith C f)
    (m : MeasurableSet K) :
    ∃ B : Set (Set G), B.Countable ∧ B.Pairwise Disjoint ∧
      (∀ L ∈ B, L ⊆ K ∧ IsCompact L ∧ Nonempty (Sheet H F f v L)) ∧
      ∀ᵐ x ∂μ, x ∈ K → ∃ L ∈ B, x ∈ L :=
  packing m (fun _ _ => patch c l j a b)

end QINilpotent.PaperII.Crossing
