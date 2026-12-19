import Overlap

namespace Tri
open Matrix Finset
open scoped ComplexOrder
noncomputable section

abbrev J (k : ℕ) := Fin (2^k)
def cp (k : ℕ) (A : Q) : M (J k) := fun i j =>
  ∏ t, A (finFunctionFinEquiv.symm i t) (finFunctionFinEquiv.symm j t)

lemma words (k : ℕ) (g : Fin k → Fin 2 → ℂ) :
    (∑ w : J k, ∏ t, g t (finFunctionFinEquiv.symm w t)) = ∏ t, ∑ i, g t i := by
  rw [Fintype.prod_sum]
  exact Equiv.sum_comp finFunctionFinEquiv.symm (fun w => ∏ t, g t (w t))

lemma cp_mul (k : ℕ) (A B : Q) : cp k A * cp k B = cp k (A*B) := by
  ext i j : 1
  simp only [cp,Matrix.mul_apply,← prod_mul_distrib]
  exact words k (fun t u => A (finFunctionFinEquiv.symm i t) u *
    B u (finFunctionFinEquiv.symm j t))

lemma cp_star (k : ℕ) (A : Q) : (cp k A)ᴴ = cp k Aᴴ := by
  ext i j : 1
  simp [cp,star_prod]

lemma cp_pos (k : ℕ) {A : Q} (h : A.PosSemidef) : (cp k A).PosSemidef := by
  obtain ⟨X,rfl⟩ := factor h
  rw [← cp_mul,← cp_star]
  exact posSemidef_self_mul_conjTranspose _

lemma cp_trace (k : ℕ) (A : Q) : (cp k A).trace = A.trace^k := by
  have h := words k (fun _ i => A i i)
  simpa only [cp,trace,diag_apply,prod_const,card_univ,Fintype.card_fin] using h

lemma cp_pair (k : ℕ) {A B : Q} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    pair (cp k A) (cp k B) = pair A B ^ k := by
  unfold pair
  rw [cp_mul,cp_trace,trReal ha hb,← Complex.ofReal_pow,Complex.ofReal_re]
  rfl

lemma am (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a*b*c ≤ ((a+b+c)/3)^3 := by
  have h : 4*a*b*c ≤ (a+b)^2*c := by nlinarith [mul_nonneg (sq_nonneg (a-b)) hc]
  nlinarith only [h,mul_nonneg (sq_nonneg (a+b-2*c))
    (show 0 ≤ 4*(a+b)+c by positivity)]

lemma jensen (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (n : ℕ) :
    3*((a+b+c)/3)^n ≤ a^n+b^n+c^n := by
  have h := (convexOn_pow (𝕜 := ℝ) n).2 (show a ∈ Set.Ici (0:ℝ) from ha)
    (show b ∈ Set.Ici (0:ℝ) from hb) (show 0 ≤ (1/2:ℝ) by norm_num)
    (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
  have g := (convexOn_pow (𝕜 := ℝ) n).2 (show (1/2)*a+(1/2)*b ∈ Set.Ici (0:ℝ)
    from show 0 ≤ (1/2)*a+(1/2)*b by positivity)
    (show c ∈ Set.Ici (0:ℝ) from hc) (show 0 ≤ (2/3:ℝ) by norm_num)
    (show 0 ≤ (1/3:ℝ) by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h g
  rw [show (a+b+c)/3=2/3*(1/2*a+1/2*b)+1/3*c by ring]
  linarith

lemma scalarBound {A B C : Q} (ha : A.PosSemidef) (hb : B.PosSemidef) (hc : C.PosSemidef)
    (ta : A.trace=1) (tb : B.trace=1) (tc : C.trace=1)
    (n : ℕ) (hn : 2 ≤ n) (L b : ℝ) (hb0 : 0 ≤ b) (hL : 3*b ≤ L) :
    L*(3*((-1/2:ℝ)^n)^2) - 6*b*((-1/2:ℝ)^n)^3 ≤
    L*(pair (cp n A) (cp n B)+pair (cp n B) (cp n C)+pair (cp n C) (cp n A)) -
    6*b*(cp n A*cp n B*cp n C).trace.re := by
  let x := (pair A B + pair B C + pair C A)/3
  have hx : 1/4 ≤ x := by unfold x; linarith [sumLower ha hb hc ta tb tc]
  have hu : x ≤ 1 := by
    have u := upperPair ha hb
    have v := upperPair hb hc
    have w := upperPair hc ha
    rw [ta,tb,Complex.one_re] at u
    rw [tb,tc,Complex.one_re] at v
    rw [tc,ta,Complex.one_re] at w
    unfold x
    linarith
  have h1 := (Complex.nonneg_iff.mp (posTr ha hb)).1
  have h2 := (Complex.nonneg_iff.mp (posTr hb hc)).1
  have h3 := (Complex.nonneg_iff.mp (posTr hc ha)).1
  have ht := cyclic (A*B*C).trace x hx hu
    (by rw [twoRe ha hb hc ta tb tc]; unfold x; ring)
    ((tripleBound ha hb hc).trans (am _ _ _ h1 h2 h3)) n hn
  have hg : 3*x^n ≤ pair A B^n+pair B C^n+pair C A^n := jensen _ _ _ h1 h2 h3 n
  rw [cp_pair n ha hb,cp_pair n hb hc,cp_pair n hc ha,cp_mul,cp_mul,cp_trace,
    pow_right_comm _ n 2,pow_right_comm _ n 3]
  norm_num
  linarith only [mul_le_mul_of_nonneg_left ht hb0,
    mul_le_mul_of_nonneg_left hg (show 0 ≤ L by linarith),
    mul_le_mul_of_nonneg_right hL (sub_nonneg.mpr (pow_le_pow_left₀ (by norm_num) hx n))]

end
end Tri
