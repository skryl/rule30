import Rule30.CompassBellApertureSevenSoundPortTideFlow

/-!
The moving ray of a stored one can be located before it reaches
the head. A change there rules out every parse with a one at that
depth. The candidate phase, prefix bits and suffix are unrestricted.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide.Source
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock precision)

theorem low (j : Nat) (u v : Word) :
    Queue.launch j (u++true::v)%2^(Queue.limit j u+1)=Queue.launch j u := by
  have a := (Queue.range j u).2
  have b := Nat.two_pow_pos (Queue.limit j u)
  rw [Queue.added,Queue.body,show 4+2*true.toNat+8*Queue.body v=2*(3+4*Queue.body v) by
    simp [Bool.toNat];omega,←Nat.mul_assoc,←Nat.pow_succ,Nat.add_comm,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by rw [Nat.pow_succ];omega)]

theorem highBit (j : Nat) (u v : Word) :
    Queue.launch j (u++true::v)%2^(Queue.limit j u+2)=
      Queue.launch j u+2^(Queue.limit j u+1) := by
  have a := (Queue.range j u).2
  have b := Nat.two_pow_pos (Queue.limit j u)
  rw [Queue.added,Queue.body,show 4+2*true.toNat+8*Queue.body v=2+4*(1+2*Queue.body v) by
    simp [Bool.toNat];omega,Nat.mul_add,←Nat.mul_assoc,
    show 2^Queue.limit j u*4=2^(Queue.limit j u+2) from (Nat.pow_add 2 (Queue.limit j u) 2).symm,
    ←Nat.pow_succ,Nat.add_comm (2^(Queue.limit j u+1)+_),←Nat.add_assoc,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by rw [Nat.pow_succ,Nat.pow_succ];omega)]

variable {c : Clock} {j n : Nat} {x : Row} {u v : Word}

theorem erased (e : c.E+n=Queue.launch j (u++true::v))
    (q : Rightmost x (c.row n) (c.tap (Queue.limit j u+1))) (k : Nat)
    (a b : Word) (l : a.length=u.length) :
    c.parse x k (a++true::b)=false := by
  apply Bool.eq_false_iff.mpr
  intro p
  have r : c.tap (Queue.limit j u+1)≤c.tap (j+1) := by
    by_cases m : j=Queue.limit j u
    · rw [m.symm];exact Int.le_refl _
    exact Int.le_of_lt (c.decreasing (by unfold Queue.limit at *;omega))
  obtain rfl := ForwardLoom.Glass.address e p (fun z h=>q.2 z (by omega))
  have t : Queue.limit k u=Queue.limit k a := by rw [Queue.limit,Queue.limit,l]
  have y : Queue.limit k u+2≤precision k (a++true::b) := by
    unfold precision Queue.limit
    rw [List.length_append,List.length_cons,l]
    omega
  have g := ForwardLoom.Glass.short (n:=n) (j:=Queue.limit k u+1) p (by omega) q.2
  rw [e,low,t,low] at g
  let z := c.offset (Queue.launch k (a++true::b)) (precision k (a++true::b))
  have f : (c.E+z)%2^(Queue.limit k u+2)=(c.E+n)%2^(Queue.limit k u+2) := by
    obtain ⟨m,h⟩ := Nat.pow_dvd_pow 2 y
    unfold z
    rw [c.offset_age,e,h,Nat.mul_assoc,Nat.add_mul_mod_self_left,highBit,t,highBit,g]
  have d := ForwardLoom.History.cancel (Nat.two_pow_pos _) f
  have w : c.tap (Queue.limit k u+1)≤c.d := by unfold Clock.tap;omega
  have h := (c.band ..).mp p _ (c.decreasing (show Queue.limit k u+1<precision k (a++true::b) by omega)) w
  exact q.1 (h.trans ((c.band ..).mp ((c.residue ..).mpr d) _ (c.decrease _) w))

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide.Source
