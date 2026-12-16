import Next672.SQCheck
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Next672.SQ


variable {m p a b x y z f g u v w t A B : ℕ}

def parity (a b : ℕ) : Bool :=
  (List.range 16).all fun t => t%2 == 0 || (List.range 16).all fun w =>
    (roots 16 ((w^2+a*t^2)%16)).isEmpty || (roots 16 ((w^2+b*t^2)%16)).isEmpty

lemma even_t (h : parity a b = true) (e : u^2=w^2+a*t^2) (r : v^2=w^2+b*t^2) :
    2∣t := by
  have s := List.all_eq_true.mp h (t%16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [Bool.or_eq_true] at s
  rcases s with he|h'
  · rw [beq_iff_eq,Nat.mod_mod_of_dvd _ (by decide : 2∣16)] at he
    exact Nat.dvd_of_mod_eq_zero he
  have j := List.all_eq_true.mp h' (w%16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hn := root_mem (by decide : 0<16) e
  have hn' := root_mem (by decide : 0<16) r
  rw [Bool.or_eq_true] at j
  rcases j with f|f
  · rw [List.isEmpty_iff.mp f] at hn;simp at hn
  · rw [List.isEmpty_iff.mp f] at hn';simp at hn'

lemma even_pm (e : u^2=w^2+a*t^2) (ht : 2∣t) : 2∣u+w ∧ 2∣u-w := by
  have h : u^2%2=w^2%2 := by
    rw [e,Nat.add_mod, Nat.mod_eq_zero_of_dvd
      (dvd_mul_of_dvd_right (dvd_pow ht (by decide : 2 ≠ 0)) _), add_zero,Nat.mod_mod]
  have sub (q : ℕ) : q^2%2=q%2 := by
    rw [Nat.pow_mod]
    have m := Nat.mod_lt q (by decide : 0<2)
    interval_cases q%2 <;> decide
  rw [sub,sub] at h
  omega

def sol (a b t : ℕ) := 0<t ∧ ∃ u v w : ℕ, 0<w ∧ u^2=w^2+a*t^2 ∧ v^2=w^2+b*t^2

lemma cancel_sol (hp : p.Prime) (ht : 0<t) (hw : 0<w) (dw : p∣w) (dt : p∣t)
    (e : u^2=w^2+a*t^2) (r : v^2=w^2+b*t^2) :
    ∃ t'<t, sol a b t' := by
  have get {k c : ℕ} (f : k^2=w^2+c*t^2) : p∣k := hp.dvd_of_dvd_pow (n:=2) (by
    rw [f];exact dvd_add (dvd_pow dw (by decide))
      (dvd_mul_of_dvd_right (dvd_pow dt (by decide)) _))
  obtain ⟨s,rfl⟩ := get e
  obtain ⟨q,rfl⟩ := get r
  obtain ⟨w',rfl⟩ := dw
  obtain ⟨t',rfl⟩ := dt
  have h : 0<t' := Nat.pos_of_mul_pos_left ht
  have l : t'<p*t' := by have := Nat.mul_le_mul_right t' hp.two_le;omega
  refine ⟨t',l,h,s,q,w',Nat.pos_of_mul_pos_left hw,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
    rw [←mul_pow,e];ring
  · apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
    rw [←mul_pow,r];ring

lemma smaller {P Q R : ℕ}
    (hP : part P z) (hQ : part Q z) (hR : part R z)
    (ep : 2∣P) (_eq : 2∣Q) (dt : 2∣t) (ht : 0<t)
    (pp : 0<P) (pq : 0<Q)
    (e : P*R=P*Q+a*t^2) (f : Q*R=P*Q+b*t^2) : ∃ t'<t, sol a b t' := by
  obtain ⟨k,x⟩ := hP.2.2
  obtain ⟨l,y⟩ := hQ.2.2
  obtain ⟨r,s⟩ := hR.2.2
  have uu : (z*k*r)^2=P*R := by rw [x,s];ring
  have vv : (z*l*r)^2=Q*R := by rw [y,s];ring
  have ww : (z*k*l)^2=P*Q := by rw [x,y];ring
  have pos : 0<z*k*l := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h] at ww
    exact (Nat.mul_pos pp pq).ne' (by simpa using ww.symm)
  have dw : 2∣z*k*l := Nat.prime_two.dvd_of_dvd_pow (n:=2)
    (by rw [ww];exact dvd_mul_of_dvd_left ep _)
  exact cancel_sol Nat.prime_two ht pos dw dt (u:=z*k*r) (v:=z*l*r)
    (by rw [uu,ww,e]) (by rw [vv,ww,f])

theorem descent (ha : b<a) (hb : 0<b) (odd : parity a b = true)
    (ms : List (ℕ × ℕ)) (pass : discharge a b ms = true) (t : ℕ) : ¬sol a b t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rintro ⟨ht,u,v,w,hw,e,r⟩
    suffices g : ∃ t'<t, sol a b t' by
      obtain ⟨h,l,q⟩ := g
      exact ih h l q
    by_cases hc : w.Coprime t
    · have dt := even_t odd e r
      have uw := (from_pair e hw (hb.trans ha) ht).1
      have vw := (from_pair r hw hb ht).1
      obtain ⟨x,hx⟩ := exists_part (show 0<u+w by omega)
      obtain ⟨f,hf⟩ := exists_part (show 0<u-w by omega)
      obtain ⟨y,hy⟩ := exists_part (show 0<v+w by omega)
      obtain ⟨g,hg⟩ := exists_part (show 0<v-w by omega)
      obtain ⟨z,hz⟩ := exists_part (show 0<u+v by omega)
      rcases forced pass ha hb hw ht hc e r hx hf hy hg hz with ⟨rfl,hyz⟩|⟨rfl,hgz⟩
      · rw [hyz] at hy
        apply smaller hx hy hz (even_pm e dt).1 (even_pm r dt).1 dt ht (by omega) (by omega)
        · nlinarith
        · nlinarith
      · rw [hgz] at hg
        apply smaller hf hg hz (even_pm e dt).2 (even_pm r dt).2 dt ht (by omega) (by omega)
        · have pr := Nat.sub_add_cancel uw.le
          have ps := Nat.sub_add_cancel vw.le
          generalize u-w=U at pr ⊢
          generalize v-w=V at ps ⊢
          rw [←pr] at e
          rw [←ps] at r
          rw [←pr,←ps]
          nlinarith only [e,r]
        · have pr := Nat.sub_add_cancel uw.le
          have ps := Nat.sub_add_cancel vw.le
          generalize u-w=U at pr ⊢
          generalize v-w=V at ps ⊢
          rw [←pr] at e
          rw [←ps] at r
          rw [←pr,←ps]
          nlinarith only [e,r]
    · obtain ⟨p,hp,dw,dt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      exact cancel_sol hp ht hw dw dt e r

end Next672.SQ
#print axioms Next672.SQ.descent
