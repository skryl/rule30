import Rule30.CompassBellCrestBorrowRoute

/-!
The remaining physical operations compare the two remaining
quotients with the live carry. This identifies their action on
both possible inputs independently of the past.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow
open HiddenTile
open Buffer (Command applyAll)

variable {a : Input} {i : Nat} {rs : List Command}

theorem shift (a : Input) (i : Nat) (e : Bool) :
    up a (i+1)<down a (i+1)+((instruction a i).next e).toNat ↔
      up a i<down a i+e.toNat := by
  have k : up a (i+1)=up a i/2 := by rw [up,up,Nat.pow_succ,Nat.div_div_eq_div_mul]
  have v : down a (i+1)=down a i/2 := by rw [down,down,Nat.pow_succ,Nat.div_div_eq_div_mul]
  rw [k,v,instruction,digit,Buffer.order,Buffer.add,Command.next]
  by_cases l : up a i%2=1 <;> by_cases r : down a i%2=1 <;> cases e <;> simp [l,r] <;> omega

theorem last (a : Input) (e : Bool) :
    (instruction a a.h).next e=true ↔ up a a.h<down a a.h+e.toNat := by
  obtain ⟨p,q⟩ := reducedTest a
  have z : down a a.h≤1 := by cases g : decide a.hit <;> rw [g] at q <;> simp at q <;> omega
  rcases show down a a.h=0 ∨ down a a.h=1 by omega with h|h <;>
    rw [instruction,p,h] <;> cases e <;> decide

theorem rest {i : Nat} {rs : List Command} (l : i≤a.h) (g : plan a=past a i++rs) (e : Bool) :
    applyAll e rs=true ↔ up a i<down a i+e.toNat := by
  by_cases k : i=a.h
  · subst i
    have z : rs=[instruction a a.h] := List.append_cancel_left g.symm
    rw [z];exact last a e
  obtain ⟨v,p⟩ := split a (show i+1≤a.h by omega)
  have t := p
  rw [recurrence,List.append_assoc] at t
  have z := List.append_cancel_left (g.symm.trans t)
  rw [z,Buffer.append,Buffer.append,Buffer.unchanged]
  exact (rest (by omega) p ((instruction a i).next e)).trans (shift a i e)
termination_by a.h-i

theorem remain (l : i<a.h) (q : plan a=headOps a i++Buffer.pass::rs) (e : Bool) :
    applyAll e rs=true ↔ up a i<down a i+e.toNat := by
  rw [headOps,List.append_assoc] at q
  have z := rest (Nat.le_of_lt l) q e
  rw [Buffer.append,Buffer.unchanged,applyAll,show Buffer.pass.next e=e by cases e <;> rfl] at z
  exact z

theorem unspent (l : i≤a.h) : a.hit ↔ up a i<down a i+(carry a i).toNat := by
  obtain ⟨v,p⟩ := split a l
  have q := decision a
  rw [p,Buffer.append,execute] at q
  rw [←rest l p,q,decide_eq_true_eq]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow
