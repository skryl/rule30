import Rule30.BobbinRelayRecControl

/-!
A smaller return for direct simulation. Each nine-cell block negates
the incoming bit. A 127-site prefix and an explicit 57-periodic tail
suffice to supply the blocks forever.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rec.Mini
open RingScan Carry Shadow.Control
set_option Elab.async false

def stock : Tape := fun i =>
  if i<127 then (0x24adaa2aeacb1c79d39843de94b5c59e:Nat).testBit i
  else (0x1246dd1983405fd:Nat).testBit ((i-127)%57)

theorem periodic : Repeats stock 127 57 := by
  intro i hi
  rw [stock,stock,if_neg (by omega),if_neg (by omega),
    show (i+57-127)%57=(i-127)%57 by omega]

theorem recursive : drop stock 9=push stock := by
  have h (i : Fin 186) : stock (9+i.val)=push stock i.val := by decide +revert +kernel
  funext i
  rw [drop]
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases small : i<186
    · exact h ⟨i,small⟩
    rw [show 9+i=9+(i-57)+57 by omega,periodic _ (by omega),ih _ (by omega)]
    exact ((periodic.push) (i-57) (by omega)).symm.trans
      (by rw [Nat.sub_add_cancel (by omega)])

theorem table (q v : Bool) (r : Carry) :
    carry (key q) stock 9=cold ∧ send (key q) stock 4=(!q) ∧
    carry r (replace (send (key q) stock) 4 v) 9=key v := by
  cases r <;> decide +revert +kernel

variable {x : Tape} {n : Nat} {q : Bool}

theorem fires (h : Entry x n q stock) : scan x (n+4)=(!q) := by
  have e := congrFun (handover x n) 4
  rw [h.signal,h.stock] at e
  exact e.trans (table q false cold).2.1

theorem switched (h : Entry x n q stock) (v : Bool) :
    Entry (replace (scan x) (n+4) v) (n+9) v stock := by
  have edit : drop (replace (scan x) (n+4) v) n=replace (send (key q) stock) 4 v := by
    have eq := handover x n
    rw [h.signal,h.stock] at eq
    rw [←eq]
    funext i
    simp only [drop,replace,show (n+i=n+4)=(i=4) by apply propext;omega]
  constructor
  · have e : state (replace (scan x) (n+4) v) n=state (scan x) n :=
      before (fun _ l => if_neg (by omega))
    rw [along,e,edit]
    exact (table q v _).2.2
  · have u : drop (replace (scan x) (n+4) v) (n+9)=drop (scan x) (n+9) := by
      funext i
      exact if_neg (by omega : n+9+i≠n+4)
    rw [u,handover,along,h.signal,h.stock,(table q v cold).1,split,h.stock,
      recursive,Shadow.Control.initial,recover]

theorem next (h : Entry x n q stock) : Entry (scan x) (n+9) (!q) stock := by
  have e : replace (scan x) (n+4) (!q)=scan x := by
    funext i
    rw [replace]
    split
    · subst i;exact (fires h).symm
    rfl
  exact e ▸ switched h (!q)

def seed (a : Bool) : Tape
  | 0 => a
  | i+1 => stock i

def value (a : Bool) : Nat → Bool
  | 0 => a
  | j+1 => !value a j

theorem start (a : Bool) (j : Nat) :
    Entry (passes (seed a) j) (1+9*j) (value a j) stock := by
  induction j with
  | zero =>
    constructor
    · cases a <;> rfl
    funext i
    rw [drop,passes,show 1+9*0+i=i+1 by omega,seed]
  | succ j ih =>
    rw [show 1+9*(j+1)=1+9*j+9 by omega]
    exact next ih

theorem read (a : Bool) (j d : Nat) (room : 5+9*j<d) :
    run (row (seed a)) (date d (j+1)) (↑(date d (j+1))-↑(5+9*j:Nat))=value a (j+1) := by
  have e := observe (seed a) d (j+1) (5+9*j) (by omega) room
  rw [atTime,Cascade.frame,Int.zero_add,passes] at e
  rw [e,show 5+9*j=1+9*j+4 by omega]
  exact fires (start a j)

end Rule30.ForwardLoom.Bobbin.Relay.Rec.Mini
