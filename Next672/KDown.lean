import Next672.KLevel
import Next672.KTurn
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

private theorem down (n : ℕ) : ∀ {x y : M} {d : ℤ}, d≤(n:ℤ) → Deep x y d →
    R3.Cong 4 (normX x d) (1+θ) := by
  induction n with
  | zero =>
    intro x y d le h
    have := h.pos
    omega
  | succ n ih =>
    intro x y d le h
    rcases h.level with c|⟨U,V,nz,fu,fv,r,v,l,c⟩
    · exact c
    obtain ⟨a,b,p⟩ := r.pair nz fu fv c
    obtain ⟨X,Y,k,t,e⟩ := p.outer
    obtain ⟨q,u⟩ := e.compare t
    have f := q.unq v
    rw [show 3-d= -k by omega] at l
    exact l.trans (u.trans (ih (by omega) t))

theorem Deep.digits {x y : M} {d : ℤ} (h : Deep x y d) :
    R3.Cong 4 (normX x d) (1+θ) := down d.toNat (by omega) h

theorem Deep.forbid {x y : M} {d : ℤ} (h : Deep x y d) :
    ¬R3.Cong 4 (normX x d) (1-θ) := by
  intro f
  have g := (h.digits.symm.trans f).g
  rw [show (1:M)+θ-(1-θ)=2*θ by ring] at g
  have := (vθ.Umul u2).le g
  omega
end Next672.K6
#print axioms Next672.K6.Deep.digits
#print axioms Next672.K6.Deep.forbid
