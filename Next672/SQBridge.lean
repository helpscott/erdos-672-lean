import Next672.SQDescent
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Next672.SQ

variable {n i j l a b f η u w : ℕ} {B : ℕ → ℕ}

structure Frame (n : ℕ) (B : ℕ → ℕ) : Prop where
  pos : ∀ i, 0 < B i
  center : ∃ z : ℕ, n.factorial * B 0 = z^2
  shape : ∀ i, 0 < i → i≤n → IsSquare (i*B i)
  link : ∀ i l, i < l → l≤n → l*B i=i*B l+(l-i)*B 0

lemma orient (P : AP) (hw : P.IsPower 2) (h : P.Pattern 2 0 ∨ P.Pattern 2 P.n) :
    ∃ B, Frame P.n B := by
  rcases h with h|h
  · refine ⟨P.term,P.term_pos,?_,?_,?_⟩
    · simpa [indexFac] using P.central hw h (Nat.zero_le _)
    · intro i il ih
      simpa [gap] using P.off_square hw h (Nat.zero_le _) ih il.ne'
    · intro i l il _
      have e := Nat.sub_add_cancel il.le
      generalize l-i=t at e ⊢
      rw [←e]
      unfold AP.term
      ring
  · refine ⟨fun i => P.term (P.n-i),fun _ => P.term_pos _,?_,?_,?_⟩
    · simpa [indexFac] using P.central hw h le_rfl
    · intro i il ih
      have g : gap (P.n-i) P.n = i := by unfold gap;omega
      simpa only [g] using P.off_square hw h le_rfl (show P.n-i≤P.n by omega) (by omega)
    · intro i l il le
      dsimp
      have k (i : ℕ) (hi : i≤P.n) : P.term (P.n-i) + i*P.d=P.term P.n := by
        unfold AP.term;rw [add_assoc,←Nat.add_mul,Nat.sub_add_cancel hi]
      have e := Nat.sub_add_cancel il.le
      suffices q : l*P.term (P.n-i)+l*i*P.d = i*P.term (P.n-l)+(l-i)*P.term P.n+l*i*P.d from
        Nat.add_right_cancel q
      calc
        _ = l*(P.term (P.n-i)+i*P.d) := by ring
        _ = (l-i+i)*P.term P.n := by rw [k i (by omega),e]
        _ = (l-i)*P.term P.n+i*(P.term (P.n-l)+l*P.d) := by rw [k l le];ring
        _ = _ := by ring

lemma rescale (H : Frame n B) (h : i < l) (le : l≤n)
    (hi : i*B i=u^2) (hl : l*B l=w^2) (hy : n.factorial*B 0=η^2)
    (hf : f^2*(l-i)=a*i*l*n.factorial) (j : ℕ) :
    (f*j*l*u)^2=(f*i*j*w)^2+a*(i*j*l*η)^2 := by
  calc
    _ = f^2*j^2*i*l*(l*B i) := by rw [show f^2*j^2*i*l*(l*B i)=f^2*j^2*l^2*(i*B i) by ring,hi];ring
    _ = f^2*i^2*j^2*(l*B l)+(f^2*(l-i))*j^2*i*l*B 0 := by rw [H.link _ _ h le];ring
    _ = (f*i*j*w)^2+a*(i*j*l)^2*(n.factorial*B 0) := by rw [hf,hl];ring
    _ = _ := by rw [hy];ring

lemma Frame.elim (H : Frame n B) (none : ∀ t, ¬sol a b t)
    (i j l f : ℕ) (pi : 0 < i) (pj : 0 < j) (il : i < l) (jl : j < l) (le : l≤n) (pf : 0 < f)
    (hf : f^2*(l-i)=a*i*l*n.factorial) (hg : f^2*(l-j)=b*j*l*n.factorial) : False := by
  obtain ⟨η,hη⟩ := H.center
  obtain ⟨u,hu⟩ := (isSquare_iff_exists_sq _).mp (H.shape _ pi (by omega))
  obtain ⟨v,hv⟩ := (isSquare_iff_exists_sq _).mp (H.shape _ pj (by omega))
  obtain ⟨w,hw⟩ := (isSquare_iff_exists_sq _).mp (H.shape _ (show 0 < l by omega) le)
  have py : 0 < η := Nat.pos_of_ne_zero (by
    intro h;rw [h] at hη
    exact (Nat.mul_pos (Nat.factorial_pos _) (H.pos _)).ne' (by simpa using hη))
  have pw : 0 < w := Nat.pos_of_ne_zero (by
    intro h;rw [h] at hw
    exact (Nat.mul_pos (pi.trans il) (H.pos _)).ne' (by simpa using hw))
  have pl := pi.trans il
  have e := rescale H il le hu hw hη hf j
  have r := rescale H jl le hv hw hη hg i
  rw [show f*j*i*w=f*i*j*w by ring,show j*i*l*η=i*j*l*η by ring] at r
  exact none (i*j*l*η) ⟨by positivity,_,_,f*i*j*w,by positivity,e,r⟩

end Next672.SQ
#print axioms Next672.SQ.orient
#print axioms Next672.SQ.Frame.elim
