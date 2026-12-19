import Powers

namespace Tri
open Matrix Finset
open scoped ComplexOrder
noncomputable section

abbrev M (ι : Type) := Matrix ι ι ℂ
abbrev Q := M (Fin 2)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped MatrixOrder Matrix.Norms.L2Operator in
lemma factor {A : M ι} (ha : A.PosSemidef) : ∃ X : M ι, A = X*Xᴴ :=
  CStarAlgebra.nonneg_iff_eq_mul_star_self.mp (Matrix.nonneg_iff_posSemidef.mpr ha)

lemma posTr {A B : M ι} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ (A*B).trace := by
  obtain ⟨X,rfl⟩ := factor ha
  rw [Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]
  simpa [Matrix.mul_assoc] using (hb.conjTranspose_mul_mul_same X).trace_nonneg

def f (X : M ι) : ℝ := (X*Xᴴ).trace.re

lemma fs (X : M ι) : f X = ∑ i, ∑ j, ‖X i j‖^2 := by
  simp [f,trace,Matrix.mul_apply,Complex.re_sum,Complex.sq_norm,Complex.normSq_apply,
    Complex.mul_re]

lemma prodBound {κ : Type} [Fintype κ] (X Y : κ → ℂ) :
    ‖∑ i, X i * Y i‖^2 ≤ (∑ i, ‖X i‖^2)*(∑ i, ‖Y i‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp_rw [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

lemma fmul (X Y : M ι) : f (X*Y) ≤ f X * f Y := by
  rw [fs,fs,fs]
  conv => rhs; arg 2; rw [sum_comm]
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro j _
  exact prodBound (X i) (fun k => Y k j)

lemma trCS (X Y : M ι) : ‖(X*Y).trace‖^2 ≤ f X * f Y := by
  have h := prodBound (fun p : ι × ι => X p.1 p.2) (fun p => Y p.2 p.1)
  simp only [Fintype.sum_prod_type] at h
  rw [fs,fs]
  conv => rhs; arg 2; rw [sum_comm]
  exact h

omit [DecidableEq ι] in
lemma trFF (X Y : M ι) : f (Xᴴ*Y) = (X*Xᴴ*(Y*Yᴴ)).trace.re := by
  unfold f
  rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc, trace_mul_comm _ X]
  simp only [Matrix.mul_assoc]

def pair (A B : M ι) := (A*B).trace.re

lemma upperPair {A B : M ι} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    pair A B ≤ A.trace.re * B.trace.re := by
  obtain ⟨X,rfl⟩ := factor ha
  obtain ⟨Y,rfl⟩ := factor hb
  unfold pair
  rw [← trFF]
  have H := fmul Xᴴ Y
  simpa only [f,conjTranspose_conjTranspose,trace_mul_comm Xᴴ X] using H

lemma squareBound {A B : M ι} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (ht : A.trace = 1) : (A*B*A).trace.re ≤ pair A B := by
  obtain ⟨X,rfl⟩ := factor ha
  have h := upperPair (posSemidef_conjTranspose_mul_self X) (hb.conjTranspose_mul_mul_same X)
  unfold pair at *
  rw [trace_mul_comm Xᴴ X, ht,Complex.one_re,one_mul] at h
  rw [trace_mul_comm (Xᴴ*X) (Xᴴ*B*X)] at h
  have rot (T : M ι) : (X*T).trace = (T*X).trace := trace_mul_comm _ _
  simp only [Matrix.mul_assoc] at h ⊢
  rw [rot,rot]
  simpa only [Matrix.mul_assoc] using h

lemma tripleBound {A B C : M ι} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) : ‖(A*B*C).trace‖^2 ≤ pair A B * pair B C * pair C A := by
  obtain ⟨X,rfl⟩ := factor ha
  obtain ⟨Y,rfl⟩ := factor hb
  obtain ⟨Z,rfl⟩ := factor hc
  unfold pair
  rw [← trFF,← trFF,← trFF]
  have he : (X*Xᴴ*(Y*Yᴴ)*(Z*Zᴴ)).trace = (Xᴴ*Y*(Yᴴ*Z)*(Zᴴ*X)).trace := by
    rw [← Matrix.mul_assoc _ Zᴴ X,trace_mul_comm _ X]
    simp only [Matrix.mul_assoc]
  rw [he]
  exact (trCS _ _).trans (mul_le_mul_of_nonneg_right (fmul _ _) (by rw [fs]; positivity))

lemma trReal {A B : M ι} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (A*B).trace = (pair A B : ℂ) :=
  Complex.ext rfl (by simpa using (Complex.nonneg_iff.mp (posTr ha hb)).2.symm)

lemma sumLower {A B C : Q} (ha : A.PosSemidef) (hb : B.PosSemidef) (hc : C.PosSemidef)
    (ta : A.trace=1) (tb : B.trace=1) (tc : C.trace=1) :
    3/4 ≤ pair A B + pair B C + pair C A := by
  let D := A+B+C-(3/2:ℝ) • (1 : Q)
  have hd : Dᴴ = D := by simp [D,ha.isHermitian.eq,hb.isHermitian.eq,hc.isHermitian.eq]
  have h := (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose D).trace_nonneg).1
  rw [hd] at h
  have h1 := upperPair ha ha
  have h2 := upperPair hb hb
  have h3 := upperPair hc hc
  unfold pair at *
  simp only [D,sub_mul,mul_sub,add_mul,mul_add,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul,trace_add,trace_sub,trace_smul,trace_one,
    ta,tb,tc,trace_mul_comm B A,trace_mul_comm C B,trace_mul_comm A C] at *
  norm_num [Complex.real_smul] at *
  linarith

lemma twoIdentity (A B C : Q) (ta : A.trace=1) (tb : B.trace=1) (tc : C.trace=1) :
    (A*B*C).trace + (C*B*A).trace = (A*B).trace+(B*C).trace+(C*A).trace-1 := by
  simp only [trace,Fin.sum_univ_two,diag_apply,Matrix.mul_apply] at *
  rw [show A 1 1 = 1 - A 0 0 by linear_combination ta,
    show B 1 1 = 1 - B 0 0 by linear_combination tb,
    show C 1 1 = 1 - C 0 0 by linear_combination tc]
  ring

lemma twoRe {A B C : Q} (ha : A.PosSemidef) (hb : B.PosSemidef) (hc : C.PosSemidef)
    (ta : A.trace=1) (tb : B.trace=1) (tc : C.trace=1) :
    (A*B*C).trace.re = (pair A B+pair B C+pair C A-1)/2 := by
  have h := congrArg Complex.re (twoIdentity A B C ta tb tc)
  have h' : (C*B*A).trace.re = (A*B*C).trace.re := by
    rw [show C*B*A = (A*B*C)ᴴ by
      simp [conjTranspose_mul,ha.isHermitian.eq,hb.isHermitian.eq,hc.isHermitian.eq,Matrix.mul_assoc]]
    rw [trace_conjTranspose]; rfl
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re,h'] at h
  unfold pair
  linarith

end
end Tri
