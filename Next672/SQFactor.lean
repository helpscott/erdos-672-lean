import Next672.SQBits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Next672.SQ


variable {A B a b u v w x y z t p : ℕ}

def part (n x : ℕ) := 0<x ∧ Squarefree x ∧ ∃ k : ℕ, n=x*k^2

lemma exists_part (hn : 0<A) : ∃ x, part A x := by
  induction A using Nat.strong_induction_on with
  | h A ih =>
    by_cases hs : Squarefree A
    · exact ⟨A, hn, hs, 1, by simp⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p,hp,d⟩ := hs
    obtain ⟨M,rfl⟩ := d
    have hm := Nat.pos_of_mul_pos_left hn
    have l : M < p*p*M := by
      have e := Nat.mul_le_mul_right M (Nat.mul_le_mul hp.two_le hp.two_le)
      omega
    obtain ⟨x,hx,s,k,r⟩ := ih M l hm
    exact ⟨x,hx,s,p*k,by rw [r];ring⟩

lemma odd_support (hp : p.Prime) (hA : 0<A) (hB : 0<B) (ha : 0<a) (ht : 0<t)
    (h : part A x) (d : p∣x) (e : A*B=a*t^2) : p∣a ∨ p∣B := by
  by_contra! no
  obtain ⟨hx,hs,k,r⟩ := h
  have hk : 0<k := Nat.pos_of_ne_zero (by rintro rfl; simp [r] at hA)
  have u := hp.factorization_pos_of_dvd hx.ne' d
  have v := (Nat.squarefree_iff_factorization_le_one hx.ne').mp hs p
  have eq := congrArg (fun m : ℕ => m.factorization p) e
  rw [Nat.factorization_mul hA.ne' hB.ne',Nat.factorization_mul ha.ne' (pow_ne_zero _ ht.ne'),
    r,Nat.factorization_mul hx.ne' (pow_ne_zero _ hk.ne'),Nat.factorization_pow,
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.add_apply,Finsupp.add_apply,
    Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd no.1,Nat.factorization_eq_zero_of_not_dvd no.2] at eq
  omega

lemma sf_support (hx : part A x) (ha : 0<a)
    (f : ∀ p : ℕ, p.Prime → p∣x → p∣a) : x∣a := by
  apply (Nat.factorization_le_iff_dvd hx.1.ne' ha.ne').mp
  intro p
  by_cases h : p.Prime ∧ p∣x
  · exact ((Nat.squarefree_iff_factorization_le_one hx.1.ne').mp hx.2.1 p).trans
      (h.1.factorization_pos_of_dvd ha.ne' (f _ h.1 h.2))
  · simp only [(Nat.factorization_eq_zero_iff x p).mpr (show ¬p.Prime ∨ ¬p∣x ∨ x=0 by tauto),
      Nat.zero_le]

lemma from_pair (e : u^2=w^2+a*t^2) (_hw : 0<w) (ha : 0<a) (ht : 0<t) :
    w<u ∧ (u+w)*(u-w)=a*t^2 := by
  have l : w<u := by
    by_contra! le
    have := Nat.pow_le_pow_left le 2
    have : 0<a*t^2 := by positivity
    omega
  constructor
  · exact l
  have r := Nat.sub_add_cancel l.le
  generalize u-w = q at r ⊢
  rw [←r] at e ⊢
  nlinarith

lemma cop_pair (e : u^2=w^2+a*t^2) (hc : w.Coprime t) : u.Coprime t := by
  apply Nat.coprime_of_dvd
  intro p hp du dt
  have uu := dvd_pow du (by decide : 2 ≠ 0)
  rw [e] at uu
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨p,hp,hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_left
      (dvd_mul_of_dvd_right (dvd_pow dt (by decide : 2 ≠ 0)) a)).mpr uu),dt⟩) hc

lemma bound_part (ha : 0<a) (ht : 0<t) (hc : w.Coprime t) (hA : 0<A) (hB : 0<B)
    (h : part A x) (e : A*B=a*t^2) (f : A=B+2*w ∨ B=A+2*w) : x∣2*a := by
  apply sf_support h (by positivity)
  intro p hp d
  by_contra no
  obtain ⟨d2,da⟩ := not_or.mp (mt hp.dvd_mul.mpr no)
  have db := (odd_support hp hA hB ha ht h d e).resolve_left da
  have dA : p∣A := by obtain ⟨k,r⟩ := h.2.2; rw [r]; exact dvd_mul_of_dvd_left d _
  have dt : p∣t := by
    have d1 := dvd_mul_of_dvd_left dA B
    rw [e] at d1
    exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp d1).resolve_left da)
  have dw : p∣2*w := by
    rcases f with g|g
    · rw [g] at dA
      exact (Nat.dvd_add_iff_right db).mpr dA
    · rw [g] at db
      exact (Nat.dvd_add_iff_right dA).mpr db
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨p,hp,(hp.dvd_mul.mp dw).resolve_left d2,dt⟩) hc

lemma partner (ha : 0<a) (ht : 0<t) (hx : part A x) (hy : part B y)
    (e : A*B=a*t^2) : (x*y*a).sqrt^2 = x*y*a := by
  obtain ⟨r,h⟩ := hx.2.2
  obtain ⟨s,g⟩ := hy.2.2
  have e' : (a*t)^2 = (r*s)^2*(x*y*a) := by
    rw [h,g] at e
    calc
      _ = a*(a*t^2) := by ring
      _ = _ := by rw [←e];ring
  have d : r*s ∣ a*t := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp ⟨_,e'⟩
  obtain ⟨z,eq⟩ := d
  have hpos : 0<r*s := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,zero_mul] at eq
    exact (Nat.mul_pos ha ht).ne' eq
  rw [eq,mul_pow] at e'
  have he := Nat.eq_of_mul_eq_mul_left (pow_pos hpos 2) e'
  rw [←he,sq z,Nat.sqrt_eq,sq]

end Next672.SQ
#print axioms Next672.SQ.bound_part
#print axioms Next672.SQ.partner
