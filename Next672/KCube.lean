import Next672.KResid
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

def Cb (x y : M) := ∃ z : M, z≠0 ∧ x=y*z^3
namespace Cb
variable {x y z w : M} {P : Place} {n : ℤ}

@[refl] lemma refl (x : M) : Cb x x := ⟨1,one_ne_zero,by ring⟩
@[symm] lemma symm (h : Cb x y) : Cb y x := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨u⁻¹,inv_ne_zero hu,by field_simp⟩
lemma trans (h : Cb x y) (k : Cb y z) : Cb x z := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := k
  exact ⟨v*u,mul_ne_zero hv hu,by ring⟩
lemma nz (h : Cb x y) (hx : x≠0) : y≠0 := by
  obtain ⟨u,_,rfl⟩ := h;intro he;apply hx;rw [he,zero_mul]
lemma mul (h : Cb x y) (g : Cb z w) : Cb (x*z) (y*w) := by
  obtain ⟨u,hu,rfl⟩ := h; obtain ⟨v,hv,rfl⟩ := g
  exact ⟨u*v,mul_ne_zero hu hv,by ring⟩
lemma div (h : Cb x y) (g : Cb z w) : Cb (x/z) (y/w) := by
  obtain ⟨u,hu,rfl⟩ := h; obtain ⟨v,hv,rfl⟩ := g
  exact ⟨u/v,div_ne_zero hu hv,by rw [div_pow,mul_div_mul_comm]⟩
lemma inv (h : Cb x y) : Cb x⁻¹ y⁻¹ := by simpa using (refl 1).div h
lemma bar (h : Cb x y) : Cb (K6.bar x) (K6.bar y) := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨K6.bar u,by rwa [map_ne_zero],by rw [map_mul,map_pow]⟩
lemma pow (h : Cb x y) (k : ℕ) : Cb (x^k) (y^k) := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨_,pow_ne_zero k hu,by ring⟩
lemma cube (h : x≠0) : Cb (x^3) 1 := ⟨_,h,by ring⟩
lemma drop (h : x≠0) (y : M) : Cb (y*x^3) y := ⟨_,h,rfl⟩
lemma drop' (h : x≠0) (y : M) : Cb (x^3*y) y := by rw [mul_comm];exact drop h y
lemma neg (h : Cb x y) : Cb (-x) y := by
  obtain ⟨u,hu,rfl⟩ := h;exact ⟨-u,neg_ne_zero.mpr hu,by ring⟩
lemma cancel (h : Cb (x*z) (y*z)) (nz : z≠0) : Cb x y := by
  obtain ⟨u,hu,e⟩ := h
  rw [mul_right_comm y] at e
  exact ⟨_,hu,mul_right_cancel₀ nz e⟩
lemma cancel' (h : Cb (z*x) (z*y)) (nz : z≠0) : Cb x y := by
  rw [mul_comm z x,mul_comm z y] at h
  exact h.cancel nz
lemma times (h : Cb x y) (z : M) : Cb (x*z) (y*z) := h.mul (.refl _)
lemma left (h : Cb x y) (z : M) : Cb (z*x) (z*y) := (refl _).mul h
lemma fourth (h : x≠0) : Cb (x^4) x := ⟨x,h,by ring⟩
lemma sqrt (h : Cb (x^2) (y^2)) (hx : x≠0) : Cb x y := by
  have hy : y≠0 := fun e => h.nz (pow_ne_zero _ hx) (by rw [e];norm_num)
  have h' := h.pow 2
  rw [←pow_mul,←pow_mul] at h'
  exact (fourth hx).symm.trans (h'.trans (fourth hy))

lemma reduce (x : M) (hx : x≠0) (k : ℕ) : Cb (x^k) (x^(k%3)) := by
  refine ⟨x^(k/3),pow_ne_zero _ hx,?_⟩
  rw [←pow_mul,mul_comm (k/3),←pow_add,Nat.mod_add_div]
lemma zreduce (x : M) (hx : x≠0) (k : ℤ) : Cb (x^k) (x^(k%3).toNat) := by
  refine ⟨x^(k/3),zpow_ne_zero _ hx,?_⟩
  rw [←zpow_natCast,Int.toNat_of_nonneg (by omega),←zpow_natCast,←zpow_mul,←zpow_add₀ hx,
    show k%3+k/3*↑(3:ℕ)=k by omega]

lemma rep (h : Cb x y) (a : P.V x n) (b : P.V y n) :
    ∃ u, P.U u ∧ x=y*u^3 := by
  obtain ⟨u,hz,he⟩ := h
  have v := P.val hz
  have e := a.unq (he.symm ▸ b.mul (v.pow 3))
  have f : P.ord u=0 := by norm_num at e;omega
  rw [f] at v
  exact ⟨_,Place.U.of_v v,he⟩

lemma fixed (h : Cb x y) (hx : x≠0) (fx : K6.bar x=x) (fy : K6.bar y=y) :
    ∃ u, u≠0 ∧ K6.bar u=u ∧ x=y*u^3 := by
  have hy := h.nz hx
  obtain ⟨u,hu,e⟩ := h
  have f := congrArg K6.bar e
  rw [fx,map_mul,map_pow,fy] at f
  have c : x^2=y^2*(u*K6.bar u)^3 := by
    calc
      x^2=x*x := by ring
      _ = (y*u^3)*(y*(K6.bar u)^3) := congrArg₂ (·*·) e f
      _ = _ := by ring
  have g : u*K6.bar u≠0 := mul_ne_zero hu (by rwa [map_ne_zero])
  refine ⟨x/(y*(u*K6.bar u)),div_ne_zero hx (mul_ne_zero hy g),?_,?_⟩
  · rw [map_div₀,fx,map_mul,fy,map_mul,invol,mul_comm (K6.bar u)]
  · rw [div_pow,mul_pow y,show y^3*(u*K6.bar u)^3=y*x^2 by rw [c];ring]
    field_simp
end Cb

end Next672.K6
#print axioms Next672.K6.Cb.fixed
#print axioms Next672.K6.Cb.rep
