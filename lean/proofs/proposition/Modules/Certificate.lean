import Copies

namespace Tri
open Matrix
open scoped ComplexOrder
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def q (R A B C : M ι) := (R*(B*A*C)).trace.re

lemma flip {R A B C : M ι} (hr : R.PosSemidef) (ha : A.PosSemidef)
    (hb : B.PosSemidef) (hc : C.PosSemidef) : q R A B C = q R A C B := by
  unfold q
  have h : (R*(B*A*C))ᴴ = C*A*B*R := by
    simp [conjTranspose_mul,hr.isHermitian.eq,ha.isHermitian.eq,
      hb.isHermitian.eq,hc.isHermitian.eq, Matrix.mul_assoc]
  rw [← trace_mul_comm (C*A*B) R,← h,trace_conjTranspose]
  rfl

def p (R A B : M ι) := (R*(A*B)).trace.re

lemma swap {R A B : M ι} (hr : R.PosSemidef) (ha : A.PosSemidef) (hb : B.PosSemidef) :
    p R A B = p R B A := by
  simpa [p,q] using flip hr (show (1 : M ι).PosSemidef by exact PosSemidef.one) ha hb

lemma quad {R A X : M ι} (hr : R.PosSemidef) (ha : A.PosSemidef)
    (hx : Xᴴ=X) : 0 ≤ q R A X X := by
  have h := ha.mul_mul_conjTranspose_same X
  rw [hx] at h
  exact (Complex.nonneg_iff.mp (posTr hr h)).1

def piece (c b : ℝ) (R A B C : M ι) :=
  c*(q R A B B + q R A C C) + 2*b*q R A B C

lemma oneSquare {R A B C : M ι} (hr : R.PosSemidef) (ha : A.PosSemidef)
    (hb : B.PosSemidef) (hc : C.PosSemidef) (c b v w : ℝ) (hcb : b ≤ c) (hb0 : 0 ≤ b) :
    0 ≤ piece c b R A B C + (c*(v^2+w^2)+2*b*v*w)*pair A R -
      2*(c*v+b*w)*p R A B - 2*(c*w+b*v)*p R A C := by
  let X := B-v • (1 : M ι)
  let Y := C-w • (1 : M ι)
  have hx : Xᴴ=X := by simp [X,hb.isHermitian.eq]
  have hy : Yᴴ=Y := by simp [Y,hc.isHermitian.eq]
  have hi := quad hr ha hx
  have hj := quad hr ha hy
  have hk := quad hr ha (show (X+Y)ᴴ = X+Y by rw [conjTranspose_add,hx,hy])
  have h := add_nonneg (mul_nonneg (sub_nonneg.mpr hcb) (add_nonneg hi hj)) (mul_nonneg hb0 hk)
  have s := flip hr ha hb hc
  have t := swap hr ha hb
  have u := swap hr ha hc
  unfold piece pair
  unfold q at s h ⊢
  unfold p at t u ⊢
  simp only [X,Y,sub_mul,mul_sub,add_mul,mul_add,Matrix.mul_smul, Matrix.smul_mul,
    Matrix.one_mul,Matrix.mul_one,trace_add,trace_sub,trace_smul,Complex.add_re,
    Complex.sub_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at h
  rw [← s, ← t, ← u] at h
  rw [trace_mul_comm A R]
  linarith only [h]

def cost (c b g : ℝ) (R A B C : M ι) :=
  piece c b R A B C + piece c b R B C A + piece c b R C A B -
  4*g*(p R A B+p R B C+p R C A)

def val (c b v w : ℝ) := c*(v^2+w^2)+2*b*v*w

lemma rowBound {R A B C : M ι} (hr : R.PosSemidef) (ha : A.PosSemidef)
    (hb : B.PosSemidef) (hc : C.PosSemidef) (c b u r v : ℝ)
    (hcb : b ≤ c) (hb0 : 0 ≤ b)
    (eq : (c+b)*v+c*u+b*r = 2*(c*r+b*u)) :
    0 ≤ cost c b (c*r+b*u) R A B C +
      val c b u r * (pair A R+pair B R+pair C R) -
      (val c b u r - val c b v v)*pair A R := by
  have h1 := oneSquare hr ha hb hc c b v v hcb hb0
  have h2 := oneSquare hr hb hc ha c b r u hcb hb0
  have h3 := oneSquare hr hc ha hb c b u r hcb hb0
  rw [swap hr ha hc] at h1
  rw [swap hr hb ha] at h2
  rw [swap hr hc hb] at h3
  unfold cost val
  linarith only [h1,h2,h3,congrArg (fun y : ℝ => y*p R A B) eq,
    congrArg (fun y : ℝ => y*p R C A) eq]

lemma rotate (c b g : ℝ) (R A B C : M ι) :
    cost c b g R B C A = cost c b g R A B C := by unfold cost; ring

lemma costAdd (c b g : ℝ) (R S A B C : M ι) :
    cost c b g (R+S) A B C = cost c b g R A B C + cost c b g S A B C := by
  simp only [cost,piece,q,p,add_mul,trace_add,Complex.add_re]
  ring

lemma pieceBound {A B C : M ι} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) (tb : B.trace=1) (tc : C.trace=1)
    (c b : ℝ) (hc0 : 0 ≤ c) :
    piece c b 1 A B C ≤ c*(pair A B+pair C A) + 2*b*(A*B*C).trace.re := by
  have h := squareBound hb ha tb
  have g := squareBound hc ha tc
  unfold piece
  rw [flip PosSemidef.one ha hb hc]
  unfold q pair
  unfold pair at h g
  rw [trace_mul_comm B A] at h
  simp only [Matrix.one_mul,← trace_mul_cycle A B C]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h g) hc0]

lemma costBound {A B C : M ι} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) (ta : A.trace=1) (tb : B.trace=1) (tc : C.trace=1)
    (c b g : ℝ) (hc0 : 0 ≤ c) :
    cost c b g 1 A B C ≤ -(4*g-2*c)*(pair A B+pair B C+pair C A) +
      6*b*(A*B*C).trace.re := by
  have h1 := pieceBound ha hb hc tb tc c b hc0
  have h2 := pieceBound hb hc ha tc ta c b hc0
  have h3 := pieceBound hc ha hb ta tb c b hc0
  rw [trace_mul_cycle B C A] at h2
  rw [← trace_mul_cycle A B C] at h3
  unfold cost
  simp only [p,Matrix.one_mul]
  unfold pair at *
  linarith only [h1,h2,h3]

lemma measureBound {A B C R S T : M ι} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) (ta : A.trace=1) (tb : B.trace=1) (tc : C.trace=1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (ht : T.PosSemidef) (hm : R+S+T=1)
    (c b u r v : ℝ) (hcb : b ≤ c) (hb0 : 0 ≤ b)
    (eq : (c+b)*v+c*u+b*r = 2*(c*r+b*u)) :
    (val c b u r - val c b v v)*(pair A R+pair B S+pair C T) ≤
      3*val c b u r - ((4*(c*r+b*u)-2*c)*(pair A B+pair B C+pair C A) -
        6*b*(A*B*C).trace.re) := by
  have a := rowBound hr ha hb hc c b u r v hcb hb0 eq
  have d := rowBound hs hb hc ha c b u r v hcb hb0 eq
  have e := rowBound ht hc ha hb c b u r v hcb hb0 eq
  rw [rotate c b _ S A B C] at d
  rw [rotate c b _ T B C A,rotate c b _ T A B C] at e
  have h := costBound ha hb hc ta tb tc c b (c*r+b*u) (hb0.trans hcb)
  rw [← hm,costAdd,costAdd] at h
  have add (D : M ι) (td : D.trace=1) : pair D R + pair D S + pair D T = 1 := by
    simp only [pair,← Complex.add_re,← trace_add,← mul_add,hm,Matrix.mul_one,td,Complex.one_re]
  linarith only [a,d,e,h,congrArg (fun y : ℝ => val c b u r*y) (add A ta),
    congrArg (fun y : ℝ => val c b u r*y) (add B tb),
    congrArg (fun y : ℝ => val c b u r*y) (add C tc)]

end
end Tri
