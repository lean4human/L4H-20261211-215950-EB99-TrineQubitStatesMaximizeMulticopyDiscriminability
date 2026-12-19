import Certificate

namespace Tri
open Matrix Finset
open scoped ComplexOrder
noncomputable section

lemma chooseT (n : ℕ) (hn : 2 ≤ n) :
    ∃ t : ℝ, -(7/100) ≤ t ∧ t ≤ 1/4 ∧
      (-1/2:ℝ)^n * (1+2*t^2) = (2+t)*t := by
  let r := (-1/2:ℝ)^n
  have h : -1/8 ≤ r ∧ r ≤ 1/4 := by
    rcases hn.eq_or_lt with h|h
    · subst n; norm_num [r]
    · have ha : |r| ≤ 1/8 := by
        unfold r
        rw [abs_pow,abs_of_neg (by norm_num : (-1/2:ℝ)<0)]
        exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) h).trans (by norm_num)
      constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2]
  let g : ℝ → ℝ := fun t => (2+t)*t - r*(1+2*t^2)
  have hc : Continuous g := by unfold g; fun_prop
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (show -(7/100:ℝ) ≤ 1/4 by norm_num)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (g (-(7/100))) (g (1/4)) by
      unfold g; constructor <;> linarith [h.1,h.2])
  exact ⟨t,ht.1,ht.2,(sub_eq_zero.mp he).symm⟩

lemma coefs (t u : ℝ) (hl : -(7/100) ≤ t) (hh : t ≤ 1/4)
    (hu : u*(1+2*t^2)=2+t) :
    3*(1-t) ≤ 4*((2+t)*(u*t)+(1-t)*u)-2*(2+t) := by
  apply le_of_mul_le_mul_right _ (show 0 < 1+2*t^2 by positivity)
  have ht : t^2 ≤ 1/16 := by nlinarith
  have ht' : t^3 ≥ -(7/100)*(1/16) := by
    nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg t)]
  have h : 0 ≤ 1+13*t-2*t^2+6*t^3 := by
    by_cases e : 0 ≤ t
    · nlinarith [show 0 ≤ t^3 by positivity]
    · have h2 : t^2 ≤ 49/10000 := by nlinarith
      nlinarith
  linear_combination -4*(t^2+t+1)*hu + h

lemma strictVal (t u : ℝ) (hl : -(7/100) ≤ t) (hh : t ≤ 1/4) (hu : 0 < u) :
    0 < val (2+t) (1-t) u (u*t) - val (2+t) (1-t) (u*t*t) (u*t*t) := by
  have ht : t^2 ≤ 1/16 := by nlinarith
  have hp : 0 < 2+3*t+t^3-6*t^4 := by
    nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg t),
      pow_le_pow_left₀ (sq_nonneg t) ht 2]
  unfold val
  convert mul_pos (sq_pos_of_pos hu) hp using 1
  ring

lemma attained (t u : ℝ) (hu : u*(1+2*t^2)=2+t) :
    let r := u*t
    let c := 2+t
    let b := 1-t
    let d := val c b u r
    let e := val c b (r*t) (r*t)
    (3*d-((4*(c*r+b*u)-2*c)*(3*r^2)-6*b*r^3))*(1+2*t^2) = 3*(d-e) := by
  dsimp only
  unfold val
  ring_nf at hu ⊢
  linear_combination (6*u^2*t^2*(-3*t^2-t-2))*hu

lemma many (A B C : Q) (ha : A.PosSemidef) (hb : B.PosSemidef) (hc : C.PosSemidef)
    (ta : A.trace=1) (tb : B.trace=1) (tc : C.trace=1)
    (n : ℕ) (hn : 2 ≤ n) (t : ℝ) (hl : -(7/100) ≤ t) (hh : t ≤ 1/4)
    (he : (-1/2:ℝ)^n*(1+2*t^2)=(2+t)*t)
    {R S T : M (J n)} (hr : R.PosSemidef) (hs : S.PosSemidef) (ht : T.PosSemidef)
    (hm : R+S+T=1) :
    pair (cp n A) R + pair (cp n B) S + pair (cp n C) T ≤ 3/(1+2*t^2) := by
  let u := (2+t)/(1+2*t^2)
  have hu : u*(1+2*t^2)=2+t := div_mul_cancel₀ _ (by positivity)
  have hup : 0 < u := div_pos (by linarith) (by positivity)
  let c := 2+t
  let b := 1-t
  let r := u*t
  have he' : (-1/2:ℝ)^n = r := by
    apply mul_right_cancel₀ (show 1+2*t^2 ≠ 0 by positivity)
    dsimp [r]
    rw [he]; linear_combination -t*hu
  have hb0 : 0 ≤ b := by unfold b; linarith
  have hcb : b ≤ c := by unfold b c; linarith
  have h := scalarBound ha hb hc ta tb tc n hn _ _ hb0 (coefs t u hl hh hu)
  rw [he'] at h
  have g := measureBound (cp_pos n ha) (cp_pos n hb) (cp_pos n hc)
    (by rw [cp_trace,ta,one_pow]) (by rw [cp_trace,tb,one_pow])
    (by rw [cp_trace,tc,one_pow]) hr hs ht hm c b u r (r*t) hcb hb0
    (by unfold c b r; ring)
  apply le_of_mul_le_mul_left _ (strictVal t u hl hh hup)
  refine g.trans ((sub_le_sub_left h _).trans ?_)
  conv => rhs; rw [← mul_div_assoc]
  apply (le_div_iff₀ (show 0 < 1+2*t^2 by positivity)).mpr
  apply le_of_eq
  rw [mul_comm _ (3:ℝ)]
  exact attained t u hu

lemma single (A B C : Q) (ha : A.PosSemidef) (hb : B.PosSemidef) (hc : C.PosSemidef)
    (ta : A.trace=1) (tb : B.trace=1) (tc : C.trace=1)
    {R S T : M (J 1)} (hr : R.PosSemidef) (hs : S.PosSemidef) (ht : T.PosSemidef)
    (hm : R+S+T=1) :
    pair (cp 1 A) R + pair (cp 1 B) S + pair (cp 1 C) T ≤ 3/(1+2*(-1/2:ℝ)^2) := by
  have h := add_le_add (add_le_add (upperPair (cp_pos 1 ha) hr)
    (upperPair (cp_pos 1 hb) hs)) (upperPair (cp_pos 1 hc) ht)
  have e := congrArg (fun U => (Matrix.trace U).re) hm
  norm_num [cp_trace,ta,tb,tc,trace_add,trace_one,J] at h e ⊢
  linarith

end
end Tri
