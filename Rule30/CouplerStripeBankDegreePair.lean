import Rule30.CouplerStripeBankDegreeSweep

/-! Any chosen lower input can change a distant write. Both old target values and both settings of this input are sampled within every full block on the same orbit. -/
namespace Rule30.WriteChain.Bank.Degree
open Carrier (Agree ray)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (slot record)
open Plan.Packed (ones ones_bit)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {x : Row} {n i s : Nat} {f : Table}

def witness (x : Row) (n a : Nat) (w : Word) (b c : Bool) :=
  (∀j : Nat,j<n → observe x a j=w j) ∧
  observe x a n=b ∧
  ray x a (↑(rank x n)-1)=false ∧
  ray x a (↑(rank x n)-2)=c ∧
  observe x (a+1) n=(b ^^ c)

theorem Cycle.inBlock (g : Cycle x n s f) (w : Word) (b : Bool) (u : Nat) :
    ∃k : Nat,k<2^(n+1) ∧ witness x n (s+4*u+4*k) w b (f w) := by
  obtain ⟨k,⟨p,d⟩,_⟩ := g.sweep u (slot w n b)
  have e (i : Nat) (l : i<n) : observe x (s+4*u+4*k) i=w i :=
    (d i (by omega)).trans (if_pos l)
  have a : observe x (s+4*u+4*k) n=b :=
    (d n (by omega)).trans (if_neg (Nat.lt_irrefl _))
  have v := g.action (u+k)
  rw [Nat.mul_add,←Nat.add_assoc,contact,g.usesLower _ _ e,a] at v
  exact ⟨k,p,e,a,v⟩

theorem Cycle.sensitive (g : Cycle x n s f) (l : i<n) :
    ∃w z : Word,sameExcept n i w z ∧ w i≠z i ∧
      ∀b : Bool,∀u : Nat,∃j k : Nat,
        j<2^(n+1) ∧ k<2^(n+1) ∧
        witness x n (s+4*u+4*j) w b (f w) ∧
        witness x n (s+4*u+4*k) z b (f z) ∧
        control x n (s+4*u+4*j)≠control x n (s+4*u+4*k) ∧
        observe x (s+4*u+4*j+1) n≠observe x (s+4*u+4*k+1) n := by
  obtain ⟨w,z,r,e,c⟩ := each _ _ g.full i l
  refine ⟨w,z,r,e,?_⟩
  intro b u
  obtain ⟨j,d,h⟩ := g.inBlock w b u
  obtain ⟨k,p,a⟩ := g.inBlock z b u
  refine ⟨j,k,d,p,h,a,?_,?_⟩
  · rw [control,control,h.2.2.2.1,a.2.2.2.1]
    exact c
  rw [h.2.2.2.2,a.2.2.2.2]
  exact (show ∀a b c : Bool,b≠c → (a ^^ b)≠(a ^^ c) by decide) _ _ _ c

end Rule30.WriteChain.Bank.Degree
