import LaneEmdenBarrier

/-! The phase-plane crossing result, with the ODE and endpoint hypotheses
explicitly exposed. It does not assert a complete PDE bifurcation theorem. -/
noncomputable section

namespace LaneEmdenRobin

theorem two_zeros_of_signs {a m b : ℝ} (ham : a < m) (hmb : m < b)
    (f : ℝ → ℝ) (hc : ContinuousOn f (Set.Icc a b))
    (ha : 0 < f a) (hm : f m < 0) (hb : 0 < f b) :
    ∃ x y : ℝ, a < x ∧ x < m ∧ m < y ∧ y < b ∧ f x = 0 ∧ f y = 0 := by
  have hl : ContinuousOn f (Set.Icc a m) :=
    hc.mono (fun x hx => ⟨hx.1, le_trans hx.2 hmb.le⟩)
  have hr : ContinuousOn f (Set.Icc m b) :=
    hc.mono (fun x hx => ⟨le_trans ham.le hx.1, hx.2⟩)
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' ham.le hl
    (show (0 : ℝ) ∈ Set.Icc (f m) (f a) from ⟨hm.le, ha.le⟩)
  obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc hmb.le hr
    (show (0 : ℝ) ∈ Set.Icc (f m) (f b) from ⟨hm.le, hb.le⟩)
  have hax : a < x := by
    rcases hx.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at hfx
      linarith
  have hxm : x < m := by
    rcases hx.2.lt_or_eq with h | h
    · exact h
    · rw [h] at hfx
      linarith
  have hmy : m < y := by
    rcases hy.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at hfy
      linarith
  have hyb : y < b := by
    rcases hy.2.lt_or_eq with h | h
    · exact h
    · rw [h] at hfy
      linarith
  exact ⟨x, y, hax, hxm, hmy, hyb, hfx, hfy⟩

/-- Conditional two-zero result in q coordinates. Initial positivity and
    initial ordering are supplied explicitly. No zero is assumed. -/
theorem phase_plane_two_crossings {p a : ℝ} (hp : 8 ≤ p)
    (ha : 0 < a) (ham : a < 1/2) (H : ℝ → ℝ)
    (hc : ContinuousOn H (Set.Icc a 1))
    (hode : ∀ x ∈ Set.Ico a (1/2), HasDerivAt H (ratioRHS p x (H x)) x)
    (hi : H a ≤ barrier a)
    (hstart : 0 < F a (a*H a)) (hend : 0 < H 1) :
    ∃ x y : ℝ, 0 < x ∧ x < 1/2 ∧ 1/2 < y ∧ y < 1 ∧
      F x (x*H x) = 0 ∧ F y (y*H y) = 0 := by
  have hc' : ContinuousOn H (Set.Icc a (1/2)) :=
    hc.mono (fun x hx => ⟨hx.1, le_trans hx.2 (by norm_num)⟩)
  have hm := midpoint_negative_of_ratio_ode hp ha ham.le H hc' hode hi
  have hf : ContinuousOn (fun x => F x (x*H x)) (Set.Icc a 1) := by
    unfold F
    fun_prop
  have hb : 0 < F 1 (1*H 1) := by
    simpa [F] using hend
  obtain ⟨x, y, hax, hxm, hmy, hyb, hfx, hfy⟩ :=
    two_zeros_of_signs ham (by norm_num : (1/2 : ℝ) < 1)
      (fun x => F x (x*H x)) hf hstart hm hb
  exact ⟨x, y, lt_trans ha hax, hxm, hmy, hyb, hfx, hfy⟩

end LaneEmdenRobin
