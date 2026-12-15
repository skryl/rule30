import Rule30.ForwardBounceWalker

/-!
The rear sensor produces its first bell at absolute age 8q, then
at successive doublings. q and the age offset are proof variables
only. The same bell sequence drives initial alignment and every
append, regardless of the contents of the remaining tape.
-/
namespace Rule30.ForwardBounce

def Schedule (B : Bells) (O q : Nat) :=
  ∀ t, B t ↔ ∃ k : Nat, O+t=8*q*2^k

def Digit (b : Bool) (Q : Nat) := if b then 6*Q else 4*Q

variable {B : Bells} {O q Q t A : Nat}

private theorem hit (h : Schedule B O q) {E k : Nat} (g : E=8*q*2^k)
    (f : O+t<E) (p : k=0 ∨ E≤2*(O+t)) (v x : Int) :
    ∃ u, O+u=E ∧ Leg B v t x u (x+v*((u:Int)-t)) := by
  let u := E-O
  have eq : O+u=E := by dsimp [u];omega
  refine ⟨u,eq,Leg.arrive v x (by omega) ((h u).mpr ⟨k,eq.trans g⟩) ?_⟩
  intro n a b l
  obtain ⟨j,d⟩ := (h n).mp l
  have jk : j<k := by
    by_cases z : j<k
    · exact z
    have := Nat.mul_le_mul_left (8*q) (Nat.pow_le_pow_right (by decide : 0<2)
      (Nat.le_of_not_gt z))
    omega
  have m := Nat.mul_le_mul_left (8*q) (Nat.pow_le_pow_right (by decide : 0<2)
    (show j+1≤k from jk))
  rw [Nat.pow_succ,←Nat.mul_assoc] at m
  omega

theorem sync (h : Schedule B O q) (g : O+t=A) (a : 0<A) (f : A≤2*q) :
    ∃ u, Align B t u ∧ O+u=16*q+A := by
  obtain ⟨s,d,l⟩ := hit h (t:=t) (E:=8*q) (k:=0) (by simp) (by omega)
    (.inl rfl) 16 0
  obtain ⟨r,e,m⟩ := hit h (E:=16*q) (k:=1) (by rw [Nat.pow_one];omega) (t:=s) (by omega)
    (.inr (by omega)) (-16) (0+16*((s:Int)-t))
  refine ⟨r+A,⟨_,_,_,_,l,m,?_⟩,by omega⟩
  rw [show 0+16*((s:Int)-t)+ -16*((r:Int)-s)= -16*(A:Int) by omega]
  exact Home.arrive _ _

private theorem advance {k : Nat} (g : Q=q*2^k) (j : Nat) :
    (8*2^j)*Q=8*q*2^(k+j) := by
  rw [g,Nat.pow_add]
  ac_rfl

theorem write (h : Schedule B O q) {k : Nat} (z : Q=q*2^k)
    (g : O+t=16*Q+A) (a : 0<A) (f : A≤2*Q) (b : Bool) :
    ∃ u, Write B b t u ∧ O+u=128*Q+A+Digit b Q := by
  obtain ⟨s,d,l⟩ := hit h (E:=32*Q) (t:=t) (advance z 2) (by omega)
    (.inr (by omega)) 16 0
  let x := 0+16*((s:Int)-t)
  obtain ⟨r,e,m⟩ := hit h (E:=64*Q) (t:=s) (advance z 3) (by omega)
    (.inr (by omega)) (lowerSpeed b) x
  let y := x+lowerSpeed b*((r:Int)-s)
  obtain ⟨v,i,n⟩ := hit h (E:=128*Q) (t:=r) (advance z 4) (by omega)
    (.inr (by omega)) 0 y
  refine ⟨v+(A+Digit b Q),⟨_,_,_,_,_,_,l,m,n,?_⟩,by omega⟩
  rw [show y+0*((v:Int)-r)= -16*(↑(A+Digit b Q):Int) by
    cases b <;> simp only [y,x,lowerSpeed,Digit,Bool.false_eq_true,if_false,if_true] <;> omega]
  exact Home.arrive _ _

end Rule30.ForwardBounce
