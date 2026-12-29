import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! Phase-plane identities for the planar Lane–Emden equation.
Source: R. Zeraoulia, DOI 10.1016/j.nonrwa.2026.104752, §§2–4.
The variables are the phase coordinates, not an assumed PDE solution. -/
noncomputable section

namespace LaneEmdenRobin

def F (q z : ℝ) : ℝ := q^2 - q + z
def Q (q z : ℝ) : ℝ := q^2 + z
def Z (p q z : ℝ) : ℝ := z * (2 - (p - 1) * q)
def Fdot (p q z : ℝ) : ℝ := (2*q - 1) * Q q z + Z p q z

theorem q_velocity_pos (q z : ℝ) (hz : 0 < z) : 0 < Q q z := by
  unfold Q
  positivity

theorem zero_locus {q z : ℝ} (h : F q z = 0) : z = q * (1-q) := by
  unfold F at h
  linarith

theorem zero_locus_interval {q z : ℝ} (h : F q z = 0) (hz : 0 < z) :
    0 < q ∧ q < 1 := by
  rw [zero_locus h] at hz
  constructor
  · by_contra! hn
    have := mul_nonpos_of_nonpos_of_nonneg hn (show 0 ≤ 1-q by linarith)
    linarith
  · by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ q by linarith) (show 1-q ≤ 0 by linarith)
    linarith

theorem Fdot_on_zero (p : ℝ) {q z : ℝ} (h : F q z = 0) :
    Fdot p q z = q * (1 - (p-1)*q*(1-q)) := by
  rw [zero_locus h]
  unfold Fdot Q Z
  ring

theorem Fdot_midpoint_negative (p : ℝ) (hp : 5 < p) :
    Fdot p (1/2) (1/4) < 0 := by
  unfold Fdot Q Z
  linarith

theorem ratio_velocity (p q z : ℝ) (hq : 0 < q) :
    (Z p q z * q - z * Q q z) / q^2 =
      (z/q) * (2 - p*q - z/q) := by
  unfold Z Q
  field_simp [ne_of_gt hq]
  <;> ring

theorem ratio_q_derivative (p q z : ℝ) (hq : 0 < q) (hz : 0 < z) :
    ((Z p q z * q - z * Q q z) / q^2) / Q q z =
      (z/q) * (2-p*q-z/q) / (q*(q+z/q)) := by
  rw [ratio_velocity p q z hq]
  have he : q*(q+z/q) = Q q z := by
    unfold Q
    field_simp [ne_of_gt hq]
    <;> ring
  rw [he]

theorem boundary_residual (s w wp wpp q z : ℝ) (hs : 0 < s)
    (hwp : s*wp = -q*w) (hwpp : s^2*wpp = (q-z)*w) :
    -s*wpp - q*wp = w/s * F q z := by
  have h1 : wp = (-q*w)/s := by
    apply (eq_div_iff (ne_of_gt hs)).2
    linear_combination hwp
  have h2 : wpp = ((q-z)*w)/s^2 := by
    apply (eq_div_iff (pow_ne_zero 2 (ne_of_gt hs))).2
    linear_combination hwpp 
  rw [h1, h2]
  unfold F
  field_simp [ne_of_gt hs]
  <;> ring

theorem F_hasDerivAt {q z : ℝ → ℝ} {t p : ℝ}
    (hq : HasDerivAt q (Q (q t) (z t)) t)
    (hz : HasDerivAt z (Z p (q t) (z t)) t) :
    HasDerivAt (fun x => F (q x) (z x)) (Fdot p (q t) (z t)) t := by
  have hd := HasDerivAt.add (HasDerivAt.sub (HasDerivAt.pow hq 2) hq) hz
  have he : Fdot p (q t) (z t) = (2 : ℝ) * q t ^ (2 - 1 : ℕ) * Q (q t) (z t) - Q (q t) (z t) + Z p (q t) (z t) := by
    unfold Fdot
    norm_num <;> ring
  rw [he]
  simpa [F, Pi.add_apply, Pi.sub_apply, Pi.pow_apply] using! hd

end LaneEmdenRobin

