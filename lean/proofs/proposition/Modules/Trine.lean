import Gram

namespace Tri
open Matrix Finset
open scoped ComplexOrder
noncomputable section

def phase : ℂ := (-1 + (Real.sqrt 3 : ℂ)*Complex.I)/2
def vector (j : L) : Fin 2 → ℂ := ![1,phase^j.val]
def tau (j : L) : Q := (1/2:ℝ) • vecMulVec (vector j) (star (vector j))
def amp (j : L) (i : Fin 2) := (Real.sqrt (1/2) : ℂ)*phase^j.val*vector j i

lemma ph : phase^2 + phase + 1 = 0 := by
  have h : (Real.sqrt 3 : ℂ)^2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold phase
  linear_combination Complex.I^2/4*h + 3/4*Complex.I_sq

lemma unitPh : star phase * phase = 1 := by
  have h : (Real.sqrt 3 : ℂ)^2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  simp [phase,Complex.conj_ofReal]
  linear_combination -Complex.I^2/4*h - 3/4*Complex.I_sq

lemma unitAmp (j : L) : star ((Real.sqrt (1/2):ℂ)*phase^j.val) *
    ((Real.sqrt (1/2):ℂ)*phase^j.val) = 1/2 := by
  have h : (Real.sqrt (1/2) : ℂ)^2 = 1/2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [star_mul,star_pow,show star (Real.sqrt (1/2) : ℂ) = (Real.sqrt (1/2):ℂ) from Complex.conj_ofReal _]
  calc
    _ = (Real.sqrt (1/2) : ℂ)^2 * (star phase * phase)^j.val := by rw [mul_pow]; ring
    _ = _ := by rw [unitPh,one_pow,mul_one,h]

lemma tau_amp (j : L) (a b : Fin 2) : tau j a b = amp j a * star (amp j b) := by
  change (1/2:ℝ) • (vector j a * star (vector j b)) = _
  rw [Complex.real_smul]
  push_cast
  unfold amp
  rw [star_mul,← unitAmp j]
  ring

lemma baseGram (i j : L) :
    ∑ a, star (amp i a)*amp j a = if i=j then 1 else (-1/2:ℂ) := by
  have ue (k : ℕ) : star (phase^k)*phase^k = 1 := by
    rw [star_pow,← mul_pow,unitPh,one_pow]
  have e : star phase = phase^2 := by
    have h : phase^3=1 := by linear_combination (phase-1)*ph
    calc
      _ = star phase * phase^3 := by rw [h,mul_one]
      _ = _ := by rw [show phase^3=phase*phase^2 by ring,← mul_assoc,unitPh,one_mul]
  have s : (Real.sqrt (1/2) : ℂ)^2 = 1/2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have g : ∑ a, star (amp i a)*amp j a =
      (1/2:ℂ) * (star (phase^i.val)*phase^j.val +
        (star (phase^i.val)*phase^j.val)^2) := by
    rw [Fin.sum_univ_two]
    simp only [amp, vector, Matrix.cons_val_zero, Matrix.cons_val_one, star_mul,star_one,
      show star (Real.sqrt (1/2) : ℂ) = (Real.sqrt (1/2):ℂ) from Complex.conj_ofReal _]
    rw [← s]
    ring
  rw [g]
  have b : phase^3=1 := by linear_combination (phase-1)*ph
  by_cases h : i=j
  · subst j; rw [ue]; norm_num
  rw [if_neg h,star_pow,e]
  have w : (phase^2)^i.val*phase^j.val = phase ∨
      (phase^2)^i.val*phase^j.val = phase^2 := by
    fin_cases i <;> fin_cases j <;> simp_all only [Fin.isValue, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
        pow_zero, pow_one, one_mul, mul_one, not_true_eq_false, false_or, or_true, true_or,
        show (phase^2)^2=phase by linear_combination phase*b,
        show phase^2*phase^2=phase by linear_combination phase*b,
        show phase*phase=phase^2 by ring] <;> norm_num at *
  rcases w with w|w <;> rw [w]
  · linear_combination ph/2
  · linear_combination ph/2 + phase/2*b

def X (k : ℕ) : Cols (J k) := fun a i => ∏ t, amp i (finFunctionFinEquiv.symm a t)

lemma gramX (k : ℕ) (i j : L) :
    ((X k)ᴴ*X k) i j = if i=j then 1 else (Complex.ofReal ((-1/2:ℝ)^k)) := by
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply,X,star_prod,← prod_mul_distrib]
  rw [words k (fun _ a => star (amp i a)*amp j a)]
  simp only [baseGram,prod_const, card_univ,Fintype.card_fin]
  split <;> simp

lemma colX (k : ℕ) (i : L) : colP (X k) i = cp k (tau i) := by
  ext a b : 1
  change X k a i * star (X k b i) = _
  simp only [X,cp,tau_amp,star_prod,prod_mul_distrib]

lemma witness (n : ℕ) (hn : 0 < n) :
    ∃ R : L → M (J n), (∀ i, (R i).PosSemidef) ∧ ∑ i, R i = 1 ∧
      ∀ A : L → Q, (∀ i, (A i).PosSemidef ∧ (A i).trace=1) →
      ∀ S : L → M (J n), (∀ i, (S i).PosSemidef) → (∑ i, S i)=1 →
      (∑ i, pair (cp n (A i)) (S i)) ≤ ∑ i, pair (cp n (tau i)) (R i) := by
  have plan : ∃ t : ℝ, (-1/2:ℝ)^n*(1+2*t^2)=(2+t)*t ∧
      ((n=1 ∧ t= -1/2) ∨ (2 ≤ n ∧ -(7/100) ≤ t ∧ t ≤ 1/4)) := by
    by_cases h : n=1
    · exact ⟨-1/2,by rw [h];norm_num,Or.inl ⟨h,rfl⟩⟩
    obtain ⟨t,l,u,e⟩ := chooseT n (by omega)
    exact ⟨t,e,Or.inr ⟨by omega,l,u⟩⟩
  obtain ⟨t,he,h⟩ := plan
  obtain ⟨R,hr,hm,hs⟩ := construct (X n) t _ he (by intro i j; simpa only [Complex.ofReal_pow] using gramX n i j)
  simp only [colX] at hs
  refine ⟨R,hr,hm,fun A ha S hp ht => le_trans ?_ hs⟩
  simp only [L,Fin.sum_univ_three] at ht ⊢
  rcases h with ⟨rfl,rfl⟩ | ⟨hn',l,u⟩
  · exact single _ _ _ (ha 0).1 (ha 1).1 (ha 2).1 (ha 0).2 (ha 1).2 (ha 2).2
      (hp 0) (hp 1) (hp 2) ht
  · exact many _ _ _ (ha 0).1 (ha 1).1 (ha 2).1 (ha 0).2 (ha 1).2 (ha 2).2 n hn'
      t l u he (hp 0) (hp 1) (hp 2) ht

end
end Tri
