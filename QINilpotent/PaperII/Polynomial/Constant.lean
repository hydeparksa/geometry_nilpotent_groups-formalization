module

public import QINilpotent.PaperII.Polynomial.Represent

/-! A functional killed by all ordinary derivatives is constant on a
connected open set. Overlapping balls give the same constant, which
is then tested against an arbitrary compactly supported function. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module MeasureTheory Measure Filter Topology Set Metric
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {Ω : Set G}
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    (ν : Measure L) [IsAddHaarMeasure ν]
    {F : Functional e Ω} {U : Set L} {a : L} {c d : ℂ}

theorem mass_test (h : U ∈ 𝓝 a) (sub : U ⊆ e.exp ⁻¹' Ω) :
    ∃ φ : Test e Ω, tsupport (value φ) ⊆ U ∧ 0 < mass ν φ := by
  obtain ⟨p,hp,cp,sp,nn,eq⟩ := exists_contDiff_tsupport_subset (n := ⊤) h
  let φ := ofChart p sp cp (hp.trans sub)
  have he : value φ = p := funext (value_ofChart _ _ _)
  refine ⟨φ,he ▸ hp,?_⟩
  rw [mass,he]
  exact sp.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero cp
    (fun z => (nn (mem_range_self z)).1) (show p a ≠ 0 by simp [eq])

def constantRegion (F : Functional e Ω) (c : ℂ) : Set L :=
  {x | ∃ U ∈ 𝓝 x, U ⊆ e.exp ⁻¹' Ω ∧
    ∀ φ : Test e Ω, tsupport (value φ) ⊆ U → F φ = mass ν φ • c}

omit [FiniteDimensional ℝ L] [BorelSpace L] in
theorem constantRegion_open (c : ℂ) : IsOpen (constantRegion ν F c) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro a ⟨U,hU,sub,eq⟩
  exact mem_of_superset (eventually_eventually_nhds.mpr hU) fun _ hx => ⟨U,hx,sub,eq⟩

theorem constantRegion_unique (h : a ∈ constantRegion ν F c) (k : a ∈ constantRegion ν F d) :
    c = d := by
  obtain ⟨U,hu,su,pu⟩ := h
  obtain ⟨V,hv,_,pv⟩ := k
  obtain ⟨φ,hφ,pos⟩ := mass_test ν (inter_mem hu hv) (inter_subset_left.trans su)
  exact smul_right_injective ℂ pos.ne'
    ((pu φ (hφ.trans inter_subset_left)).symm.trans (pv φ (hφ.trans inter_subset_right)))

theorem constantRegion_cover (h : ∀ v, weakOrd e Ω v F = 0)
    (ha : e.exp ⁻¹' Ω ∈ 𝓝 a) : ∃ c, a ∈ constantRegion ν F c := by
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp ha
  have room : closedBall a (2*(r/2)) ⊆ e.exp ⁻¹' Ω := by rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have sub := (ball_subset_closedBall.trans (closedBall_subset_closedBall
    (half_le_self hr.le))).trans hb
  have near := ball_mem_nhds a (half_pos hr)
  obtain ⟨ψ,hψ,pos⟩ := mass_test ν near sub
  refine ⟨(mass ν ψ)⁻¹ • F ψ,ball a (r/2),near,sub,fun φ hφ => ?_⟩
  rw [smul_comm,local_swap ν room h hφ hψ,inv_smul_smul₀ pos.ne']

theorem constant_of_weakOrd (ho : IsOpen Ω) (hc : IsConnected Ω)
    (h : ∀ v, weakOrd e Ω v F = 0) : ∃ c : ℂ, Represents ν F (fun _ => c) := by
  have con := e.exp.isConnected_preimage.mpr hc
  have ex (x : L) (hx : x ∈ e.exp ⁻¹' Ω) := constantRegion_cover ν h
    ((ho.preimage e.exp.continuous).mem_nhds hx)
  obtain ⟨x,hx⟩ := con.nonempty
  obtain ⟨c,hc⟩ := ex x hx
  let S := ⋃ d, ⋃ _ : d ≠ c, constantRegion ν F d
  have os : IsOpen S := isOpen_iUnion fun d => isOpen_iUnion fun _ => constantRegion_open ν d
  have dis : Disjoint (constantRegion ν F c) S := by
    apply disjoint_left.mpr
    intro y hy hs
    obtain ⟨d,k⟩ := mem_iUnion.mp hs
    obtain ⟨ne,hd⟩ := mem_iUnion.mp k
    exact ne (constantRegion_unique ν hd hy)
  have cover : e.exp ⁻¹' Ω ⊆ constantRegion ν F c ∪ S := by
    intro y hy
    obtain ⟨d,hd⟩ := ex y hy
    by_cases he : d = c
    · exact Or.inl (he ▸ hd)
    · exact Or.inr (mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨he,hd⟩⟩)
  have all := con.isPreconnected.subset_left_of_subset_union
    (constantRegion_open ν c) os dis cover ⟨x,hx,hc⟩
  have eq : F = density ν (continuous_const (y := c)) := by
    apply local_ext
    intro y hy
    obtain ⟨U,hu,_,p⟩ := all hy
    exact ⟨U,hu,fun φ hφ => (p φ hφ).trans (density_const ν c φ).symm⟩
  exact ⟨c,contDiff_const,fun φ => by rw [eq]; rfl⟩

end QINilpotent.PaperII.Weak
