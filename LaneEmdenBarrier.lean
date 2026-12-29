import LaneEmdenPhasePlane
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-! Exact strict barrier certificate, Proposition 4.1.
The polynomial inequalities use positive Bernstein-basis certificates,
with all identities checked by ring rather than numerical approximation. -/
noncomputable section

namespace LaneEmdenRobin

def B (q : ℝ) : ℝ := 1/4 + 2*q/5 + 3*q^2/5
def K (q : ℝ) : ℝ := 7*q*(1/4+q/5+q^2/5)
def C0 (q : ℝ) : ℝ := 2-8*q+7*B q*q^2
def C1 (q : ℝ) : ℝ := -1+7*B q*q
noncomputable def barrier (q : ℝ) : ℝ := 2*Real.exp (-K q)
noncomputable def G (p q : ℝ) : ℝ :=
  2-p*q-barrier q+7*B q*q*(q+barrier q)
def P (q : ℝ) : ℝ :=
  2352*q^5+3920*q^4+4648*q^3+140*q^2-805*q+200

theorem K_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ K q := by
  unfold K
  positivity

theorem barrier_pos (q : ℝ) : 0 < barrier q := by
  unfold barrier
  positivity

theorem barrier_hasDerivAt (q : ℝ) :
    HasDerivAt barrier (-7*B q*barrier q) q := by
  have hid := hasDerivAt_id' q
  have hk : HasDerivAt K (7*B q) q := by
    have hpoly := HasDerivAt.add (HasDerivAt.add (hasDerivAt_const q (1/4 : ℝ)) (HasDerivAt.div_const hid 5)) (HasDerivAt.div_const (HasDerivAt.pow hid 2) 5)
    have hraw := HasDerivAt.mul (HasDerivAt.const_mul 7 hid) hpoly
    have he : 7*B q = 7*1*(1/4+q/5+q^2/5)+(7*q)*(0+1/5+((2:ℝ)*q^(2-1:ℕ)*1)/5) := by
      unfold B
      norm_num <;> ring
    rw [he]
    have hfun : K = ((fun x : ℝ => 7*x)*(((fun _ : ℝ => (1/4:ℝ)) + fun x => x/5) + fun x => x^2/5)) := by
      funext x
      simp [K, Pi.mul_apply, Pi.add_apply]
    rw [hfun]
    simpa using! hraw
  have he : -7*B q*barrier q = 2*(Real.exp (-K q)*(-(7*B q))) := by
    unfold barrier
    ring
  rw [he]
  simpa [barrier, Pi.neg_apply] using! (HasDerivAt.const_mul 2 (HasDerivAt.exp (HasDerivAt.neg hk)))

theorem G8_identity (q : ℝ) : G 8 q = C0 q + 2*Real.exp (-K q)*C1 q := by
  unfold G barrier C0 C1
  ring

theorem G_mono_exponent {p q : ℝ} (hp : 8 ≤ p) (hq : 0 ≤ q) :
    G p q ≤ G 8 q := by
  unfold G
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) hq]

theorem C1_small_neg {q : ℝ} (ha : 0 ≤ q) (hb : q ≤ (8/25)) :
    0 < -C1 q := by
  have hx : 0 ≤ q-0 := sub_nonneg.mpr ha
  have hy : 0 ≤ (8/25)-q := sub_nonneg.mpr hb
  have hcert : -C1 q =
      (1223/156250) +
      (155027/5120)*(q-0)^0*((8/25)-q)^3 +
      (377581/5120)*(q-0)^1*((8/25)-q)^2 +
      (245281/5120)*(q-0)^2*((8/25)-q)^1 +
      (1223/5120)*(q-0)^3*((8/25)-q)^0 := by
    unfold C1 B
    ring
  rw [hcert]
  positivity


theorem P_positive {q : ℝ} (ha : 0 ≤ q) (hb : q ≤ (8/25)) :
    0 < P q := by
  have hx : 0 ≤ q-0 := sub_nonneg.mpr ha
  have hy : 0 ≤ (8/25)-q := sub_nonneg.mpr hb
  have hcert : P q =
      (2537944/78125) +
      (102242625/2048)*(q-0)^0*((8/25)-q)^5 +
      (707973125/4096)*(q-0)^1*((8/25)-q)^4 +
      (25141875/128)*(q-0)^2*((8/25)-q)^3 +
      (198276875/2048)*(q-0)^3*((8/25)-q)^2 +
      (119564875/2048)*(q-0)^4*((8/25)-q)^1 +
      (153261917/4096)*(q-0)^5*((8/25)-q)^0 := by
    unfold P
    ring
  rw [hcert]
  positivity


theorem C0_middle_neg {q : ℝ} (ha : (8/25) ≤ q) (hb : q ≤ (11/30)) :
    0 < -C0 q := by
  have hx : 0 ≤ q-(8/25) := sub_nonneg.mpr ha
  have hy : 0 ≤ (11/30)-q := sub_nonneg.mpr hb
  have hcert : -C0 q =
      (239267/1953125) +
      (6328368/245)*(q-(8/25))^0*((11/30)-q)^4 +
      (269489376/1715)*(q-(8/25))^1*((11/30)-q)^3 +
      (537149619/1715)*(q-(8/25))^2*((11/30)-q)^2 +
      (442724946/1715)*(q-(8/25))^3*((11/30)-q)^1 +
      (130758924/1715)*(q-(8/25))^4*((11/30)-q)^0 := by
    unfold C0 B
    ring
  rw [hcert]
  positivity


theorem C0_C1_middle_neg {q : ℝ} (ha : (8/25) ≤ q) (hb : q ≤ (11/30)) :
    0 < -(C0 q+2*C1 q) := by
  have hx : 0 ≤ q-(8/25) := sub_nonneg.mpr ha
  have hy : 0 ≤ (11/30)-q := sub_nonneg.mpr hb
  have hcert : -(C0 q+2*C1 q) =
      (11407/675000) +
      (656654214/12005)*(q-(8/25))^0*((11/30)-q)^4 +
      (426213132/2401)*(q-(8/25))^1*((11/30)-q)^3 +
      (467851905/2401)*(q-(8/25))^2*((11/30)-q)^2 +
      (181534950/2401)*(q-(8/25))^3*((11/30)-q)^1 +
      (8555250/2401)*(q-(8/25))^4*((11/30)-q)^0 := by
    unfold C0 C1 B
    ring
  rw [hcert]
  positivity


theorem C1_large_pos {q : ℝ} (ha : (11/30) ≤ q) (hb : q ≤ (1/2)) :
    0 < C1 q := by
  have hx : 0 ≤ q-(11/30) := sub_nonneg.mpr ha
  have hy : 0 ≤ (1/2)-q := sub_nonneg.mpr hb
  have hcert : C1 q =
      (2533/22500) +
      (7599/160)*(q-(11/30))^0*((1/2)-q)^3 +
      (72273/160)*(q-(11/30))^1*((1/2)-q)^2 +
      (130653/160)*(q-(11/30))^2*((1/2)-q)^1 +
      (66651/160)*(q-(11/30))^3*((1/2)-q)^0 := by
    unfold C1 B
    ring
  rw [hcert]
  positivity


theorem upper_numerator_neg {q : ℝ} (ha : (11/30) ≤ q) (hb : q ≤ (1/2)) :
    0 < -((1+K q)*C0 q+2*C1 q) := by
  have hx : 0 ≤ q-(11/30) := sub_nonneg.mpr ha
  have hy : 0 ≤ (1/2)-q := sub_nonneg.mpr hb
  have hcert : -((1+K q)*C0 q+2*C1 q) =
      (1/25) +
      (1832323521/3200)*(q-(11/30))^0*((1/2)-q)^7 +
      (5053068537/1280)*(q-(11/30))^1*((1/2)-q)^6 +
      (2905674831/256)*(q-(11/30))^2*((1/2)-q)^5 +
      (1117182375/64)*(q-(11/30))^3*((1/2)-q)^4 +
      (973488375/64)*(q-(11/30))^4*((1/2)-q)^3 +
      (1844582625/256)*(q-(11/30))^5*((1/2)-q)^2 +
      (391381875/256)*(q-(11/30))^6*((1/2)-q)^1 +
      (6834375/128)*(q-(11/30))^7*((1/2)-q)^0 := by
    unfold K C0 C1 B
    ring
  rw [hcert]
  positivity


theorem exp_neg_lower (x : ℝ) : 1-x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

theorem exp_neg_upper {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1/(1+x) := by
  have hpos : 0 < 1+x := by linarith
  apply (le_div_iff₀ hpos).2
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
  have he : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add]
    norm_num
  rw [he] at h
  linarith

theorem G8_small {q : ℝ} (hq : 0 < q) (hb : q ≤ 8/25) : G 8 q < 0 := by
  have hc : C1 q ≤ 0 := by linarith [C1_small_neg hq.le hb]
  have h := mul_le_mul_of_nonpos_right (exp_neg_lower (K q)) hc
  have hp := P_positive hq.le hb
  have hid : C0 q+2*(1-K q)*C1 q = -(q*P q)/200 := by
    unfold C0 C1 K B P
    ring
  rw [G8_identity]
  have hn : -(q*P q)/200 < 0 := by
    have := mul_pos hq hp
    linarith
  linarith

theorem G8_middle {q : ℝ} (ha : 8/25 ≤ q) (hb : q ≤ 11/30) : G 8 q < 0 := by
  rw [G8_identity]
  by_cases hc : C1 q ≤ 0
  · have h := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-K q)).le hc
    linarith [C0_middle_neg ha hb]
  · have hk := K_nonneg (show 0 ≤ q by linarith)
    have he : Real.exp (-K q) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h := mul_le_mul_of_nonneg_right he (le_of_lt (lt_of_not_ge hc))
    linarith [C0_C1_middle_neg ha hb]

theorem G8_large {q : ℝ} (ha : 11/30 ≤ q) (hb : q ≤ 1/2) : G 8 q < 0 := by
  have hk := K_nonneg (show 0 ≤ q by linarith)
  have hd : 0 < 1+K q := by linarith
  have hc := C1_large_pos ha hb
  have h := mul_le_mul_of_nonneg_right (exp_neg_upper hk) hc.le
  have hn : C0 q+2*(1/(1+K q))*C1 q < 0 := by
    apply (mul_lt_mul_iff_left₀ hd).1
    have he : (C0 q+2*(1/(1+K q))*C1 q)*(1+K q) =
        (1+K q)*C0 q+2*C1 q := by
      field_simp [ne_of_gt hd]
      <;> ring
    rw [he, zero_mul]
    linarith [upper_numerator_neg ha hb]
  rw [G8_identity]
  linarith

theorem residual_negative {p q : ℝ} (hp : 8 ≤ p) (hq : 0 < q)
    (hb : q ≤ 1/2) : G p q < 0 := by
  apply lt_of_le_of_lt (G_mono_exponent hp hq.le)
  by_cases h1 : q ≤ 8/25
  · exact G8_small hq h1
  by_cases h2 : q ≤ 11/30
  · exact G8_middle (le_of_lt (lt_of_not_ge h1)) h2
  · exact G8_large (le_of_lt (lt_of_not_ge h2)) hb

theorem barrier_half_lt : barrier (1/2) < 1/2 := by
  have hs := Real.sum_le_exp_of_nonneg (x := (7/5 : ℝ)) (by norm_num) 6
  have he : 4 < Real.exp (7/5 : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs
    linarith
  have hk : K (1/2) = 7/5 := by norm_num [K]
  unfold barrier
  rw [hk, Real.exp_neg, inv_eq_one_div]
  have h : 1/Real.exp (7/5 : ℝ) < 1/4 := by
    apply (div_lt_iff₀ (Real.exp_pos _)).2
    linarith
  linarith

noncomputable def ratioRHS (p q h : ℝ) : ℝ := h*(2-p*q-h)/(q*(q+h))

theorem contact_velocity_lt {p q : ℝ} (hp : 8 ≤ p) (hq : 0 < q)
    (hb : q ≤ 1/2) :
    ratioRHS p q (barrier q) < -7*B q*barrier q := by
  have hφ := barrier_pos q
  have hd : 0 < q*(q+barrier q) := by positivity
  have h := mul_neg_of_pos_of_neg hφ (residual_negative hp hq hb)
  unfold G at h
  unfold ratioRHS
  apply (div_lt_iff₀ hd).2
  linarith

/-- The fencing comparison uses the actual scalar ODE, and initial ordering
    at some positive a. No condition on the unknown value at 1/2 is assumed. -/
theorem ratio_le_barrier {p a : ℝ} (hp : 8 ≤ p) (ha : 0 < a)
    (hab : a ≤ 1/2) (H : ℝ → ℝ)
    (hc : ContinuousOn H (Set.Icc a (1/2)))
    (hode : ∀ x ∈ Set.Ico a (1/2), HasDerivAt H (ratioRHS p x (H x)) x)
    (hi : H a ≤ barrier a) :
    ∀ x ∈ Set.Icc a (1/2), H x ≤ barrier x := by
  intro x hx
  apply image_le_of_deriv_right_lt_deriv_boundary hc
      (fun y hy => (hode y hy).hasDerivWithinAt) hi barrier_hasDerivAt _ hx
  intro y hy hyEq
  rw [hyEq]
  exact contact_velocity_lt hp (lt_of_lt_of_le ha hy.1) hy.2.le

theorem midpoint_negative_of_ratio_ode {p a : ℝ} (hp : 8 ≤ p) (ha : 0 < a)
    (hab : a ≤ 1/2) (H : ℝ → ℝ)
    (hc : ContinuousOn H (Set.Icc a (1/2)))
    (hode : ∀ x ∈ Set.Ico a (1/2), HasDerivAt H (ratioRHS p x (H x)) x)
    (hi : H a ≤ barrier a) :
    F (1/2) ((1/2)*H (1/2)) < 0 := by
  have h := ratio_le_barrier hp ha hab H hc hode hi (1/2) ⟨hab, le_rfl⟩
  have he := barrier_half_lt
  unfold F
  linarith

end LaneEmdenRobin
