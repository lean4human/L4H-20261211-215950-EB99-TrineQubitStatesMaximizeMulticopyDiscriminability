import Bound

namespace Tri
open Matrix Finset
open scoped ComplexOrder
noncomputable section

abbrev L := Fin 3

-- The two spectral spaces are the line through the all-ones vector and its orthogonal complement.
def proj : M L := fun _ _ => 1/3
def spec (x y : ℝ) : M L := x • (1-proj) + y • proj

lemma spec_mul (x y a b : ℝ) : spec x y * spec a b = spec (x*a) (y*b) := by
  have h : proj * proj = proj := by
    ext i j : 1
    simp only [Matrix.mul_apply,proj,Fin.sum_univ_succ]
    norm_num
  have h1 : (1-proj)*(1-proj) = 1-proj := by
    rw [sub_mul,Matrix.one_mul,mul_sub,Matrix.mul_one,h,sub_self,sub_zero]
  simp only [spec,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul, h1,h,
    show (1-proj)*proj=0 by rw [sub_mul,h,Matrix.one_mul,sub_self],
    show proj*(1-proj)=0 by rw [mul_sub,h,Matrix.mul_one,sub_self],
    smul_zero,zero_add,add_zero,smul_smul,mul_comm a x,mul_comm b y]

lemma spec_star (x y : ℝ) : (spec x y)ᴴ = spec x y := by
  have h : projᴴ = proj := by ext i j : 1; simp [proj]
  simp [spec,h]

lemma spec_entry (x y : ℝ) (i j : L) :
    spec x y i j = ((if i=j then (2*x+y)/3 else (y-x)/3 : ℝ) : ℂ) := by
  by_cases h : i=j <;> simp [spec,proj,Matrix.one_apply,h,Complex.real_smul] <;> ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Cols (ι : Type) := Matrix ι L ℂ
def colP (X : Cols ι) (i : L) : M ι :=
  vecMulVec (fun a => X a i) (star (fun a => X a i))

lemma colPos (X : Cols ι) (i : L) : (colP X i).PosSemidef :=
  posSemidef_vecMulVec_self_star _

lemma colSum (V : Cols ι) : ∑ i, colP V i = V * Vᴴ := by
  ext i j : 1
  rw [Matrix.sum_apply, Matrix.mul_apply]
  rfl

lemma colPair (X V : Cols ι) (i : L) :
    pair (colP X i) (colP V i) = ‖(Vᴴ * X) i i‖^2 := by
  let x := fun a => X a i
  let v := fun a => V a i
  have h : (Vᴴ*X) i i = star v ⬝ᵥ x := rfl
  change (vecMulVec x (star x) * vecMulVec v (star v)).trace.re = _
  rw [h, vecMulVec_mul_vecMulVec,trace_vecMulVec,dotProduct_smul]
  have e : star x ⬝ᵥ v = star (star v ⬝ᵥ x) := by
    simp [dotProduct,star_sum,mul_comm]
  rw [e, dotProduct_comm x, Complex.sq_norm]
  simp [Complex.normSq_apply,Complex.mul_re]

lemma residual (X : Cols ι) (x y : ℝ) (he : Xᴴ*X = spec x y * spec x y) :
    ∃ V : Cols ι, Vᴴ * X = spec x y ∧ (1 - V*Vᴴ).PosSemidef := by
  let C := spec x⁻¹ y⁻¹
  let B := spec x y
  have h1 : C*B*B=B := by
    unfold C B
    rw [spec_mul,spec_mul]
    by_cases hx : x=0 <;> by_cases hy : y=0 <;> simp [hx,hy,inv_mul_cancel₀,mul_inv_cancel₀]
  have h2 : C*B*C=C := by
    unfold C B
    rw [spec_mul,spec_mul]
    by_cases hx : x=0 <;> by_cases hy : y=0 <;> simp [hx,hy,inv_mul_cancel₀,mul_inv_cancel₀]
  let V := X*C
  have h3 : Vᴴ*X=B := by
    unfold V
    rw [conjTranspose_mul,show Cᴴ=C from spec_star _ _,Matrix.mul_assoc,he,← Matrix.mul_assoc]
    exact h1
  refine ⟨V,h3,?_⟩
  have h4 : V*(Vᴴ*V)=V := by
    have h5 : Vᴴ*V=B*C := by rw [← h3,Matrix.mul_assoc]
    rw [h5]
    change X*C*(B*C)=X*C
    rw [Matrix.mul_assoc,← Matrix.mul_assoc C,h2]
  have hi : V*Vᴴ*(V*Vᴴ)=V*Vᴴ := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc V Vᴴ V,h4]
  have hp := posSemidef_self_mul_conjTranspose ((1:M ι)-V*Vᴴ)
  rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul V Vᴴ,conjTranspose_conjTranspose,
    sub_mul,Matrix.one_mul,mul_sub,Matrix.mul_one,hi,sub_self,sub_zero] at hp
  exact hp

lemma construct (X : Cols ι) (t r : ℝ) (he : r*(1+2*t^2)=(2+t)*t)
    (hgram : ∀ i j, (Xᴴ*X) i j = if i=j then 1 else (r : ℂ)) :
    ∃ R : L → M ι, (∀ i, (R i).PosSemidef) ∧ ∑ i, R i = 1 ∧
      3/(1+2*t^2) ≤ ∑ i, pair (colP X i) (R i) := by
  let d := Real.sqrt (1/(1+2*t^2))
  let x := d*(1-t)
  let y := d*(1+2*t)
  have hd : d^2*(1+2*t^2)=1 := by
    unfold d
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]
  have hg : Xᴴ * X = spec x y * spec x y := by
    rw [spec_mul]
    ext i j : 1
    rw [spec_entry,hgram]
    unfold x y
    by_cases h : i=j
    · rw [if_pos h,if_pos h,← Complex.ofReal_one]
      congr 1
      linear_combination -hd
    · rw [if_neg h,if_neg h]
      congr 1
      linear_combination -r*hd+d^2*he
  obtain ⟨V,hv,hp⟩ := residual X x y hg
  let R : L → M ι := fun i => colP V i + if i=0 then 1-V*Vᴴ else 0
  refine ⟨R,fun i => (colPos V i).add ?_,?_,?_⟩
  · split <;> [exact hp;exact PosSemidef.zero]
  · simp [R,sum_add_distrib,colSum]
  · have hl (i : L) : d^2 ≤ pair (colP X i) (R i) := by
      have ha : pair (colP X i) (colP V i) = d^2 := by
        rw [colPair,hv,spec_entry,if_pos rfl,
          show (2*x+y)/3=d by unfold x y; ring,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      rw [← ha]
      have hb : (if i=0 then 1-V*Vᴴ else (0 : M ι)).PosSemidef := by
        split <;> [exact hp; exact PosSemidef.zero]
      simp only [R,pair,mul_add,trace_add,Complex.add_re]
      exact le_add_of_nonneg_right (Complex.nonneg_iff.mp (posTr (colPos X i) hb)).1
    have hs := sum_le_sum (s:=univ) (fun i _ => hl i)
    simp only [sum_const,card_univ,L,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hs
    rwa [show 3/(1+2*t^2)=3*d^2 by
      apply (div_eq_iff (by positivity : 1+2*t^2 ≠ 0)).mpr
      linear_combination -3*hd]

end
end Tri
