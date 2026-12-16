import Next672.KAlpha
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

variable {x y : M} {k n : ℤ} {P : Place}
lemma Deq.sq (h : Deq x y) : y^2 = x^3-243+162*x-27*x^2 := by
  rw [h,mul_pow,w2];ring
lemma v162 : R3.V 162 24 := by
  rw [show (162:M)=3^4*2 by ring];exact (v3.pow 4).mulU u2
lemma v243 : R3.V 243 30 := by
  rw [show (243:M)=3^5 by ring];exact v3.pow 5

lemma Deq.small (h : Deq x y) (fx : bar x=x) (fy : bar y=y) (v : R3.V x (2*k)) :
    k ≤ 4 := by
  by_contra! l
  have g : R3.G (27*x^2) 38 := v27.g.mul' (v.g.pow 2) (by norm_num;omega)
  have r (t : R3.V (x^3-243) 30) : False := by
    have a : R3.V (y^2) 30 := by
      rw [h.sq]
      exact (t.add (v162.g.mul v.g) (by omega)).sub g (by decide)
    exact (by decide : ¬(4:ℤ)∣30) (square_four fy a)
  by_cases hk : k=5
  · subst k
    have u := Place.U.of_v ((v.div (vθ.pow 5)).congr (by decide))
    have d : (x/θ^5)^3 * 243=x^3 := by
      rw [div_pow,show (θ^5)^3=(θ^3)^5 by ring,θ3];norm_num
    rcases sign_cube u (by simp [fx]) with j|j
    · have a := j.g.mul v243.g
      rw [sub_mul,d,one_mul] at a
      have b : R3.V (y^2) 34 := by
        rw [h.sq]
        exact ((v162.mul v).add' a (by decide)).sub g (by decide)
      exact (by decide : ¬(4:ℤ)∣34) (square_four fy b)
    · have a := j.g.mul v243.g
      rw [sub_mul,d,neg_mul,one_mul] at a
      apply r
      rw [show x^3-243= -(243*2)+(x^3- -243) by ring]
      exact (v243.mulU u2).neg.add a (by decide)
  apply r
  exact v243.sub' (v.g.pow 3) (by norm_num;omega)

lemma bebar (fx : bar x=x) (fy : bar y=y) : bar (be x y)=y-w*(3*x-9) := by
  simp [be,fx,fy,map_ofNat];ring
lemma Deq.product (h : Deq x y) (fx : bar x=x) (fy : bar y=y) :
    be x y * bar (be x y)=x^3 := by rw [bebar fx fy];exact h.prod
lemma Deq.valuations (h : Deq x y) (hx : x≠0) (fx : bar x=x) (fy : bar y=y)
    (st : P.Stable) : ∃ k : ℤ, P.V x (2*k) ∧ P.V (be x y) (3*k) := by
  have r := P.val (h.nz hx)
  have v := r.mul (r.bar st)
  rw [h.product fx fy] at v
  have u := P.val hx
  have e := v.unq (u.pow 3)
  norm_num at e
  exact ⟨P.ord (be x y)-P.ord x,u.congr (by omega),r.congr (by omega)⟩

lemma ratio_cong (h : P.V (bar x) k) (g : P.G (x-bar x) (k+n)) :
    P.Cong n (ratio x) 1 := by
  rw [Place.Cong,ratio,div_sub_one h.ne]
  exact g.div' h (by omega)

lemma Deq.r3 (h : Deq x y) (hx : x≠0) (fx : bar x=x) (fy : bar y=y) :
    R3.Cong 2 (ratio (be x y)) 1 := by
  obtain ⟨d,v,r⟩ := h.valuations hx fx fy st3
  have l := h.small fx fy v
  apply ratio_cong (r.bar st3)
  rw [bebar fx fy,show be x y-(y-w*(3*x-9))=2*w*(3*x)-2*w*9 by unfold be;ring]
  have j := vw.Umul u2
  exact (j.g.mul' (v3.g.mul v.g) (by omega)).sub (j.g.mul' v9.g (by omega))

lemma Deq.r2 (h : Deq x y) (hx : x≠0) (fx : bar x=x) (fy : bar y=y) :
    R2.Cong 1 (ratio (be x y)) 1 := by
  obtain ⟨d,v,r⟩ := h.valuations hx fx fy st2
  have g := r.bar st2
  have e : be x y-bar (be x y) = 2*w*(3*x-9) := by rw [bebar fx fy];unfold be;ring
  have j := vtwo2.mulU (w2c.unit R2.u1 (by decide))
  have b : R2.U 9 := by rw [show (9:M)=3*3 by ring];exact uthree2.mul uthree2
  have a := v.Umul uthree2
  by_cases l : 0<d
  · have s := j.mul (b.v.sub' a.g (by omega))
    rw [←e] at s
    have := s.le (r.g.sub g.g)
    omega
  apply ratio_cong g
  rw [e]
  exact j.g.mul' (a.g.sub (b.reg.g.mono (by omega))) (by omega)

theorem Deq.beta (h : Deq x y) (hx : x≠0) (fx : bar x=x) (fy : bar y=y) :
    ∃ i : Fin 3, Cb (be x y) (delta^i.val) := by
  have e : Cb (be x y ^ 2) (ratio (be x y)) := by
    have nz : bar (be x y)≠0 := by rw [map_ne_zero];exact h.nz hx
    exact ⟨x,hx,by rw [ratio,←h.product fx fy];field_simp⟩
  obtain ⟨i,hi⟩ := dual_reps (((h.dual hx fx fy).pow 2).cb e.symm) (h.r3 hx fx fy) (h.r2 hx fx fy)
  have g := (e.trans hi).pow 2
  rw [←pow_mul,←pow_mul] at g
  exact ⟨⟨i.val*2%3,by omega⟩,(Cb.fourth (h.nz hx)).symm.trans (g.trans (Cb.reduce _ delta_ne _))⟩

end Next672.K6
#print axioms Next672.K6.Deq.beta
