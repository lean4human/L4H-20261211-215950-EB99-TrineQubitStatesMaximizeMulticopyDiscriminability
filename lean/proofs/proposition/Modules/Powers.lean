import Mathlib

namespace Tri
open Complex

private lemma nearAux (z : ℂ) (x : ℝ) (hx : 1 ≤ x) (hx' : x ≤ 9/8)
    (h : z.re = 4 - 3*x) (hz : ‖z‖^2 ≤ x^3) :
    z.im^2 ≤ 9*(x-1) ∧ ‖z‖ ≤ 6/5 := by
  have h1 : x^3 ≤ (9/8:ℝ)^3 := by gcongr
  have he := Complex.sq_norm z
  rw [Complex.normSq_apply] at he
  constructor
  · rw [h] at he
    nlinarith [mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ 7-x by linarith)]
  · nlinarith

private lemma imAux (z : ℂ) (hz : ‖z‖ ≤ 6/5) (n : ℕ) (hn : 3 ≤ n) :
    |(z^n).im| ≤ 2/3*(2:ℝ)^n * |z.im| := by
  have ha : ∀ m : ℕ, |(z^(m+1)).im| ≤ ((m:ℝ)+1)*(6/5)^m*|z.im| := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hr : |(z^(m+1)).re| ≤ (6/5:ℝ)^(m+1) :=
        (abs_re_le_norm _).trans (by rw [norm_pow]; gcongr)
      have hs := (abs_re_le_norm z).trans hz
      rw [pow_succ _ (m+1), mul_im]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, Nat.cast_succ, pow_succ (6/5:ℝ)]
      rw [pow_succ (6/5:ℝ)] at hr
      nlinarith only [mul_le_mul_of_nonneg_right hr (abs_nonneg z.im),
        mul_le_mul ih hs (abs_nonneg _) (by positivity)]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hb : ∀ a : ℕ, (3+(a:ℝ))*(6/5)^(2+a) ≤ 2/3*(2:ℝ)^(3+a) := by
    intro a
    induction a with
    | zero => norm_num
    | succ a ih =>
      simp only [← Nat.add_assoc, pow_succ, Nat.cast_succ]
      nlinarith [show 0 ≤ (a:ℝ)*(6/5)^(2+a) by positivity, show 0 ≤ (6/5:ℝ)^(2+a) by positivity]
  have hl := ha (2+m)
  rw [show 2+m+1 = 3+m by omega, Nat.cast_add, Nat.cast_ofNat,
      show (2:ℝ)+m+1=3+m by ring] at hl
  exact hl.trans (mul_le_mul_of_nonneg_right (hb m) (abs_nonneg _))

private lemma near (z : ℂ) (x : ℝ) (hx : 1 ≤ x) (hx' : x ≤ 9/8)
    (h : z.re = 4-3*x) (hz : ‖z‖^2 ≤ x^3) (n : ℕ) (hn : 3 ≤ n) :
    |(z^n).re-1| ≤ 3/2*(2:ℝ)^n*(x^n-1) := by
  obtain ⟨hi,hl⟩ := nearAux z x hx hx' h hz
  have hr : |z.re| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hd : |z.re-1| = 3*(x-1) := by rw [abs_of_nonpos (by linarith)]; ring_nf; linarith
  induction n, hn using Nat.le_induction with
  | base =>
    have hh : |z.re^3-1| ≤ 9*(x-1) := by
      rw [abs_le,h]
      constructor <;> nlinarith [mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ 2-x by linarith),
        mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (4-3*x)),sq_nonneg (x-1)]
    rw [show (z^3).re-1 = (z.re^3-1)-3*z.re*z.im^2 by
      simp only [pow_succ, pow_zero, Complex.mul_re, Complex.mul_im, one_re, one_im]; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg z.im), abs_of_pos (by norm_num : (0:ℝ)<3)]
    nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg z.im),
      mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ x+2 by linarith)]
  | succ n hn ih =>
    have ha : |(z^n).im*z.im| ≤ 6*(2:ℝ)^n*(x-1) := by
      rw [abs_mul]
      have H := mul_le_mul_of_nonneg_right (imAux z hl n hn) (abs_nonneg z.im)
      rw [mul_assoc, ← sq, sq_abs] at H
      nlinarith only [H,mul_le_mul_of_nonneg_left hi (show 0 ≤ (2:ℝ)^n by positivity)]
    rw [pow_succ, mul_re, show (z^n).re*z.re-(z^n).im*z.im-1 =
       ((z^n).re-1)*z.re + (z.re-1) - (z^n).im*z.im by ring]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) ha).trans ?_)
    rw [abs_mul, hd]
    have hb := mul_le_mul ih hr (abs_nonneg _) (abs_nonneg _ |>.trans ih)
    have hc : (8:ℝ) ≤ 2^n := by
      linarith [ (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hn)]
    have hf : 3*(x-1) ≤ x^n-1 := by
      have hh := pow_le_pow_right₀ hx hn
      nlinarith [mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ x+2 by linarith)]
    rw [pow_succ, pow_succ x]
    nlinarith only [sub_nonneg.mpr hx,hb, mul_le_mul_of_nonneg_left hf (show 0 ≤ (2:ℝ)^n by positivity),
      mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hx),
      mul_nonneg (mul_nonneg (show 0 ≤ (2:ℝ)^n by positivity)
        (sub_nonneg.mpr (one_le_pow₀ hx : 1 ≤ x^n))) (sub_nonneg.mpr hx)]

private lemma far (z : ℂ) (x : ℝ) (hx : 9/8 ≤ x) (hx' : x ≤ 4)
    (hz : ‖z‖^2 ≤ x^3) (n : ℕ) (hn : 3 ≤ n) :
    |(z^n).re-1| ≤ 3/2*(2:ℝ)^n*(x^n-1) := by
  have hx1 : 1 ≤ x := by linarith
  refine (abs_sub _ _).trans ((add_le_add_left (abs_re_le_norm _) _).trans ?_)
  rw [norm_pow,abs_one]
  have ha : (8:ℝ) ≤ 2^n := by
    linarith [pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hn]
  by_cases hb : x ≤ 3/2
  · have hc : ‖z‖ ≤ (5/8)*(2*x) := by nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg x)]
    have hd : ‖z‖^n ≤ (5/8)^3*(2*x)^n := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hc n).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)
        (by positivity)
    rw [mul_pow] at hd
    have he : (9/8:ℝ)^3 ≤ x^n :=
      (pow_le_pow_left₀ (by norm_num) hx 3).trans (pow_le_pow_right₀ hx1 hn)
    nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ (2:ℝ)^n by positivity)]
  · have hc : ‖z‖ ≤ 2*x := by nlinarith [mul_le_mul_of_nonneg_right hx' (sq_nonneg x)]
    have hd := pow_le_pow_left₀ (norm_nonneg _) hc n
    rw [mul_pow] at hd
    have he : (3/2:ℝ)^3 ≤ x^n :=
      (pow_le_pow_left₀ (by norm_num) (le_of_not_ge hb) 3).trans (pow_le_pow_right₀ hx1 hn)
    nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ (2:ℝ)^n by positivity)]

lemma cyclic (z : ℂ) (x : ℝ) (hx : 1/4 ≤ x) (hx' : x ≤ 1)
    (h : z.re = (3*x-1)/2) (hz : ‖z‖^2 ≤ x^3) (n : ℕ) (hn : 2 ≤ n) :
    (z^n).re - (-1/8:ℝ)^n ≤ 3/2*(x^n-(1/4:ℝ)^n) := by
  rcases hn.eq_or_lt with he|hn
  · subst n
    have H := re_le_norm (z^2)
    rw [norm_pow] at H
    nlinarith [mul_nonneg (sub_nonneg.mpr hx)
      (show 0 ≤ -x^2+5/4*x+5/16 by nlinarith)]
  have ha : ‖(-8:ℂ)*z‖^2 ≤ (4*x)^3 := by
    rw [norm_mul,norm_neg,Complex.norm_ofNat,mul_pow]
    linarith
  have hb : |(((-8:ℂ)*z)^n).re-1| ≤ 3/2*(2:ℝ)^n*((4*x)^n-1) := by
    rcases le_total (4*x) (9/8) with ht|ht
    · exact near _ _ (by linarith) ht (by norm_num; linarith) ha n hn
    · exact far _ _ ht (by linarith) ha n hn
  have hc : (((-8:ℂ)*z)^n).re-1 = (-8:ℝ)^n*((z^n).re-(-1/8:ℝ)^n) := by
    rw [mul_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
      mul_re,ofReal_re,ofReal_im,mul_sub,← mul_pow]
    norm_num
  rw [hc,abs_mul,abs_pow,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<8)] at hb
  apply le_of_mul_le_mul_left _ (show 0 < (8:ℝ)^n by positivity)
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans (hb.trans ?_)
  have h8 : (8:ℝ)^n*(1/4:ℝ)^n=2^n := by rw [← mul_pow]; norm_num
  have h2 : (2:ℝ)^n*4^n = 8^n := by rw [← mul_pow]; norm_num
  rw [mul_pow]
  nlinarith only [h8, congrArg (fun y : ℝ => y*x^n) h2]

end Tri
