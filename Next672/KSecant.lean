import Next672.KDown
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors
variable {X Y A B m z : M} {d : ℤ}

lemma chord (p : Eeq X Y) (q : Eeq A B) (n : X-A≠0) (e : m*(X-A)=Y+B) :
    Eeq (m^2-9-X-A) (-Y-m*(m^2-9-X-A-X)) := by
  unfold Eeq at *
  have h : m*(Y-B)=X^2+X*A+A^2+9*(X+A)+6 := by
    apply mul_right_cancel₀ n
    linear_combination (Y-B)*e+p-q
  linear_combination p+(m^2-9-X-A-X)*(h-m*e)

lemma near_neg : R3.U (1-θ) := Place.U.of_v (R3.u1.v.sub vθ.g (by decide))
lemma near_pos : R3.U (1+θ) := R3.u1.addG vθ.g (by decide)
lemma near_mul : R3.Cong 4 ((1+θ)*(1-θ)) 1 := by
  rw [Place.Cong,show (1+θ)*(1-θ)-1= -(θ^2) by ring]
  exact (vθ.g.pow 2).neg

lemma norm_forbid (p : Eeq X Y) (fx : bar X=X) (fy : bar Y=Y)
    (hd : 0<d) (c : R3.Cong 4 (normX X d) (1-θ)) : False := by
  have r := c.unit near_neg (by decide)
  have n : X≠0 := left_ne_zero_of_mul r.ne
  have v := R3.val n
  have e := (v.mul (zθ (2*d))).unq r.v
  obtain ⟨k,hk,u,w⟩ := p.outside fx fy (fun s => by have := v.le s.g;omega)
  have a := v.unq u
  rw [show k=d by omega] at u w
  exact (show Deep X Y d from ⟨p,fx,fy,hd,u,w⟩).forbid c

theorem separation (p : Eeq X Y) (q : Eeq A B)
    (fx : bar X=X) (fy : bar Y=Y) (fa : bar A=A) (fb : bar B=B)
    (rx : R3.Reg X) (ra : R3.Reg A)
    (cy : R3.Cong 6 Y 1) (cb : R3.Cong 6 B 1)
    (hd : 0<d) (l : X-A=z*θ^d) (cz : R3.Cong 4 (z^2) (1+θ)) : False := by
  have uz := sq_unit (cz.unit near_pos (by decide))
  have n : X-A≠0 := by rw [l];exact mul_ne_zero uz.ne (zθ_ne _)
  let m:=(Y+B)/(X-A)
  have fm : bar m=m := by simp [m,fx,fy,fa,fb]
  have g : m*(X-A)=Y+B := div_mul_cancel₀ _ n
  have a := chord p q n g
  apply norm_forbid a (by simp [fm,map_ofNat,fx,fa]) (by simp [fm,map_ofNat,fx,fy,fa]) hd
  have t : R3.Cong 4 ((Y+B)^2) 1 := by
    have u := cy.add cb
    rw [show (1:M)+1=2 by ring] at u
    apply ((u.pow (u.reg (by decide) u2.reg) u2.reg 2).mono (by decide)).trans
    rw [Place.Cong,show (2:M)^2-1=3 by ring]
    exact v3.g.mono (by decide)
  have c : R3.Cong 4 ((m*θ^d)^2) (1-θ) := by
    apply Place.Cong.mul_cancel (z:=z^2) _ (uz.pow 2)
    rw [←mul_pow,mul_assoc,mul_comm (θ^d),←l,g,mul_comm (1-θ)]
    exact t.trans (((cz.right near_neg.reg).trans near_mul).symm)
  apply Place.Cong.trans _ c
  rw [Place.Cong,normX,mul_pow m,zθ_pow,show d*↑(2:ℕ)=2*d by norm_num;ring,
    show (m^2-9-X-A)*θ^(2*d)-m^2*θ^(2*d)= -(9+X+A)*θ^(2*d) by ring]
  exact (((v9.g.reg (by decide)).add rx).add ra).neg.mul_g ((zθ _).g.mono (by omega))
end Next672.K6
#print axioms Next672.K6.separation
