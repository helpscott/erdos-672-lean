import Next672.SQBits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Next672.SQ

open Oct Finset

def options (n p : ℕ) := ((List.range (n+2)).map (word n 2 p)).eraseDups

def coeff (a b c d i : ℕ) : ℕ := 2^read a i*(3^read b i*(5^read c i*7^read d i))

def agree (n a b c d t : ℕ) : Bool :=
  a == word n 2 2 t && b == word n 2 3 t && c == word n 2 5 t && d == word n 2 7 t

def smallTest (n : ℕ) : Bool :=
  (options n 2).all fun a =>
  (options n 3).all fun b =>
  (options n 5).all fun c =>
  (options n 7).all fun d =>
  common 8 2 (coeff a b c d) n == 0 || common 3 3 (coeff a b c d) n == 0 ||
    (centers n 2).any (agree n a b c d)

theorem ok (P : AP) (p : ℕ) : word P.n 2 p (P.peak p) ∈ options P.n p := by
  rw [options,List.mem_eraseDups]
  exact List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le (P.peak_le _)),rfl⟩

theorem allSmall :
    (range 9).filter Nat.Prime = ({2,3,5,7}:Finset ℕ) := by decide

def used (P : AP) (p : ℕ) := word P.n 2 p (P.peak p)

theorem coeff_eq (P : AP) (l : P.n≤8) {i : ℕ} (hi : i≤P.n) :
    basisCoef P.n 2 P.peak i=coeff (used P 2) (used P 3) (used P 5) (used P 7) i := by
  have sub : (range (P.n+1)).filter Nat.Prime ⊆ (range 9).filter Nat.Prime := by
    intro p hp
    simp only [mem_filter,mem_range] at hp ⊢
    exact ⟨by omega,hp.2⟩
  have exp (p : ℕ) (pr : p.Prime) :
      read (used P p) i = (column P.n 2 p (P.peak p) i).val := by
    unfold used
    rw [word_eq pr (by omega),code]
    exact read_pack ((vfit _ _).up (by decide)) (Nat.lt_succ_of_le hi)
  unfold basisCoef
  rw [prod_subset sub,allSmall]
  · simp [coeff,exp 2 (by decide),exp 3 (by decide),exp 5 (by decide),exp 7 (by decide)]
  · intro p hp he
    have pr := (mem_filter.mp hp).2
    have ll : P.n<p := by
      by_contra! h
      exact he (mem_filter.mpr ⟨mem_range.mpr (by omega),pr⟩)
    simp [column_large hi pr ll]

theorem result (n : ℕ) (l : n≤8) (h : smallTest n=true) : Classified n 2 := by
  intro P e hw
  subst n
  have hC : ∀ i≤P.n, ∃ x : ℕ, P.term i =
      coeff (used P 2) (used P 3) (used P 5) (used P 7) i*x^2 := by
    intro i hi
    rw [←coeff_eq P l hi]
    exact P.representatives hw (by decide) hi
  have h8 := compatible (m:=8) (p:=2) P _ (by decide) (by decide) (by decide) hC
  have h3 := compatible (m:=3) (p:=3) P _ (by decide) (by decide) (by decide) hC
  unfold smallTest at h
  have ha := List.all_eq_true.mp h _ (ok P 2)
  have hb := List.all_eq_true.mp ha _ (ok P 3)
  have hc := List.all_eq_true.mp hb _ (ok P 5)
  have hd := List.all_eq_true.mp hc _ (ok P 7)
  simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true,agree,Bool.and_eq_true] at hd
  rcases hd with ((h0|h0)|⟨t,ht,⟨⟨u,v⟩,w⟩,z⟩)
  · exact (h8 h0).elim
  · exact (h3 h0).elim
  refine ⟨t,ht,fun p pr le => ?_⟩
  apply (word_iff (by decide : 2≤64) pr (by omega)).mp
  have pp : p∈(range 9).filter Nat.Prime := mem_filter.mpr ⟨mem_range.mpr (by omega),pr⟩
  rw [allSmall] at pp
  simp at pp
  rcases pp with rfl|rfl|rfl|rfl
  · exact u
  · exact v
  · exact w
  · exact z

end Next672.SQ
#print axioms Next672.SQ.result
