import Next672.SQFactor
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Next672.SQ


variable {m p a b x y z f g u v w t A B : ℕ}

def divisors (n : ℕ) : List ℕ :=
  (List.range (n+1)).filter fun x => 0<x && n%x==0 &&
    (List.range (x.sqrt+1)).all (fun j => j<2 || x%(j*j)!=0)

def linked (a x : ℕ) : List ℕ :=
  (divisors (2*a)).filter fun f => (x*f*a).sqrt^2 == x*f*a

lemma member (h : part A x) (ha : 0<a) (d : x∣a) : x∈divisors a := by
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd ha d)),?_⟩
  rw [Bool.and_eq_true,Bool.and_eq_true,List.all_eq_true]
  refine ⟨⟨decide_eq_true h.1,beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd d)⟩,?_⟩
  intro j _
  by_cases hj : j<2
  · simp [hj]
  · have : x%(j*j)≠0 := by
      intro e
      have hz : IsUnit j := h.2.1 j (Nat.dvd_of_mod_eq_zero e)
      rw [Nat.isUnit_iff] at hz
      omega
    simp [this]

lemma both (ha : 0<a) (ht : 0<t) (hw : 0<w) (hc : w.Coprime t)
    (e : u^2=w^2+a*t^2) (x1 : part (u+w) x) (x2 : part (u-w) f) :
    x∈divisors (2*a) ∧ f∈linked a x := by
  obtain ⟨l,h⟩ := from_pair e hw ha ht
  have eq : u+w=u-w+2*w := by omega
  exact ⟨member x1 (by positivity) (bound_part ha ht hc (by omega) (by omega) x1 h (.inl eq)),
    List.mem_filter.mpr ⟨member x2 (by positivity) (bound_part ha ht hc (by omega) (by omega)
      x2 (by rw [mul_comm];exact h) (.inr eq)),beq_iff_eq.mpr (partner ha ht x1 x2 h)⟩⟩

def roots (m r : ℕ) : List ℕ := (List.range m).filter fun x => x*x%m == r

lemma root_mem (hm : 0<m) (e : u^2=w^2+a*t^2) :
    u%m ∈ roots m (((w%m)^2+a*(t%m)^2)%m) := by
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ hm),beq_iff_eq.mpr ?_⟩
  rw [←sq]
  have eu := (Nat.mod_modEq u m).pow 2
  rw [e] at eu
  exact eu.trans (((Nat.mod_modEq w m).pow 2).add (((Nat.mod_modEq t m).pow 2).mul_left a)).symm

def rows (a b m p : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range m).flatMap fun w =>
  (List.range m).flatMap fun t =>
  if w%p=0 ∧ t%p=0 then [] else
  (roots m ((w^2+a*t^2)%m)).flatMap fun u =>
  (roots m ((w^2+b*t^2)%m)).map fun v => (u,v,w)

theorem mem_rows (hm : 0<m) (hp : p.Prime) (d : p∣m)
    (e : u^2=w^2+a*t^2) (r : v^2=w^2+b*t^2) (hc : w.Coprime t) :
    (u%m,v%m,w%m) ∈ rows a b m p := by
  apply List.mem_flatMap.mpr
  refine ⟨w%m,List.mem_range.mpr (Nat.mod_lt _ hm),List.mem_flatMap.mpr
    ⟨t%m,List.mem_range.mpr (Nat.mod_lt _ hm),?_⟩⟩
  have no : ¬(w%m%p=0 ∧ t%m%p=0) := by
    rw [Nat.mod_mod_of_dvd w d,Nat.mod_mod_of_dvd t d]
    exact fun z => Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,hp,Nat.dvd_of_mod_eq_zero z.1,Nat.dvd_of_mod_eq_zero z.2⟩ hc
  rw [ite_eq_right no]
  exact List.mem_flatMap.mpr ⟨_,root_mem hm e,List.mem_map.mpr ⟨_,root_mem hm r,rfl⟩⟩

def allowed (a b m p x y z f g : ℕ) : Bool :=
  (rows a b m p).any fun r =>
    let u:=r.1
    let v:=r.2.1
    let w:=r.2.2
    (residues m x).testBit ((u+w)%m) &&
    (residues m y).testBit ((v+w)%m) &&
    (residues m z).testBit ((u+v)%m) &&
    (residues m f).testBit ((u+m-w)%m) &&
    (residues m g).testBit ((v+m-w)%m)

lemma plus_res (hm : 0<m) (h : part (u+w) x) :
    (residues m x).testBit ((u%m+w%m)%m) = true := by
  obtain ⟨k,r⟩ := h.2.2
  apply yes_square hm (z:=k)
  rw [←r]
  exact (Nat.mod_modEq u m).add (Nat.mod_modEq w m)

lemma minus_res (hm : 0<m) (l : w≤u) (h : part (u-w) x) :
    (residues m x).testBit ((u%m+m-w%m)%m) = true := by
  obtain ⟨k,r⟩ := h.2.2
  apply yes_square hm (z:=k)
  rw [←r]
  have e : u%m+m ≡ u [MOD m] := by simp [Nat.ModEq]
  exact e.sub (by have := Nat.mod_lt w hm;omega) l (Nat.mod_modEq w m)

def fitsMod (a b x y z f g : ℕ) (c : ℕ × ℕ) : Bool :=
  if 0<c.1 ∧ Nat.Prime c.2 ∧ c.2∣c.1 then allowed a b c.1 c.2 x y z f g else true

def discharge (a b : ℕ) (ms : List (ℕ × ℕ)) : Bool :=
  (divisors (2*a)).all fun x =>
  (linked a x).all fun f =>
  (divisors (2*b)).all fun y =>
  (linked b y).all fun g =>
  (divisors (2*(a-b))).all fun z =>
  (x==z && y==z) || (f==z && g==z) || !(ms.all (fitsMod a b x y z f g))

theorem forced {ms : List (ℕ × ℕ)} (passed : discharge a b ms = true)
    (ha : b<a) (hb : 0<b) (hw : 0<w) (ht : 0<t) (hc : w.Coprime t)
    (e : u^2=w^2+a*t^2) (r : v^2=w^2+b*t^2)
    (x1 : part (u+w) x) (x2 : part (u-w) f)
    (y1 : part (v+w) y) (y2 : part (v-w) g) (z1 : part (u+v) z) :
    (x=z ∧ y=z) ∨ (f=z ∧ g=z) := by
  have hl := hb.trans ha
  obtain ⟨hx,hf⟩ := both hl ht hw hc e x1 x2
  obtain ⟨hy,hg⟩ := both hb ht hw hc r y1 y2
  have uw := (from_pair e hw hl ht).1
  have vw := (from_pair r hw hb ht).1
  have eq : u^2=v^2+(a-b)*t^2 := by
    rw [e,r,Nat.sub_mul]
    have := Nat.mul_le_mul_right (t^2) ha.le
    omega
  obtain ⟨vu,ep⟩ := from_pair eq (by omega) (by omega) ht
  have hz := member z1 (show 0<2*(a-b) by omega) (bound_part (by omega) ht
    (cop_pair r hc) (by omega) (by omega) z1 ep (.inl (by omega)))
  have good : ms.all (fitsMod a b x y z f g)=true := by
    apply List.all_eq_true.mpr
    rintro ⟨m,p⟩ _
    unfold fitsMod
    split
    · next hh =>
        obtain ⟨hm,hp,hd⟩ := hh
        refine List.any_eq_true.mpr ⟨_,mem_rows hm hp hd e r hc,?_⟩
        simp only [Bool.and_eq_true]
        exact ⟨⟨⟨⟨plus_res hm x1,plus_res hm y1⟩,plus_res hm z1⟩,minus_res hm uw.le x2⟩,
          minus_res hm vw.le y2⟩
    · rfl
  unfold discharge at passed
  have i := List.all_eq_true.mp passed _ hx
  have j := List.all_eq_true.mp i _ hf
  have k := List.all_eq_true.mp j _ hy
  have l := List.all_eq_true.mp k _ hg
  have t' := List.all_eq_true.mp l _ hz
  simpa [good] using t'

end Next672.SQ
#print axioms Next672.SQ.forced
