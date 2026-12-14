import Rule30.CompassRadixProtect

/-!
An exact projection onto any block and its successors. Each upper
command occurs once per period, with all intervening writes below
the selected block. Its address is shifted by the block start.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Radix

def atCarry (w : Nat) (p : Program) (i r : Nat) :=
  modulus w p i*r+(modulus w p i-1)

theorem baseCarry (w : Nat) (p : Program) (i r : Nat) :
    atCarry w p i r+1=modulus w p i*(r+1) := by
  have := positive w p i
  rw [atCarry,Nat.mul_succ];omega

theorem spacing (w : Nat) (p : Program) (i r : Nat) :
    atCarry w p i (r+1)=atCarry w p i r+modulus w p i := by
  rw [atCarry,atCarry,Nat.mul_succ];omega

theorem under {w : Nat} (a : 0<w) (p : Program) (i r : Nat) {j : Nat}
    (e : 0<j) (f : j<modulus w p i) :
    pointer w p (atCarry w p i r+j)<start w i := by
  by_cases u : start w i≤pointer w p (atCarry w p i r+j)
  · have v := (boundary a p _ i).mp u
    rw [Nat.add_right_comm,baseCarry] at v
    have z := Nat.mod_eq_zero_of_dvd v
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt f] at z
    omega
  omega

theorem raiseCarry (w : Nat) (p : Program) (i r : Nat) :
    atCarry w p (i+1) r=(top w p+1)*atCarry (w+1) p.tail i r+top w p := by
  have v := baseCarry w p (i+1) r
  rw [modulus,Nat.mul_assoc,←baseCarry,Nat.mul_succ] at v;omega

theorem carryPointer (w : Nat) (p : Program) (r : Nat) :
    pointer w p ((top w p+1)*r+top w p)=w+1+pointer (w+1) p.tail r := by
  rw [pointer,Nat.mul_add_mod,Nat.mod_eq_of_lt (Nat.lt_succ_self _),
    if_neg (by omega),Nat.mul_add_div (Nat.succ_pos _),Nat.div_eq_of_lt (Nat.lt_succ_self _),
    Nat.add_zero r]

theorem projected (w : Nat) (p : Program) (i r : Nat) :
    pointer w p (atCarry w p i r)=start w i+pointer (w+i) (p.drop i) r := by
  induction i generalizing w p with
  | zero => simp [start,atCarry,modulus]
  | succ i ih =>
    rw [raiseCarry,carryPointer,ih,start,show w+1+i=w+(i+1) by omega,
      show p.tail.drop i=p.drop (i+1) by rw [←List.drop_one,List.drop_drop,Nat.add_comm]]
    omega

theorem descend {w d : Nat} {p : Program} {x : Nat} (a : d<top w p)
    (e : sign w (top w p) (rank (w+1) p.tail x)=true) :
    pointer w p ((top w p+1)*x+d)=top w p-d-1 := by
  rw [pointer,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega),if_pos a,
    Nat.mul_add_div (Nat.succ_pos _),Nat.div_eq_of_lt (by omega),Nat.add_zero x,e,if_pos rfl]

end Rule30.Rotor.Front.Pair.Compass.Radix
