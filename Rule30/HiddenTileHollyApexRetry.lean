import Rule30.HiddenTileHollyApexCounter

/-! These tables receive no input-dependent western command.
A stopped word can circulate in either phase 3 (pending) or phase 5
(firing). A gate affects only the choice between those two codes. -/
namespace Rule30.TagRelay.Apex.Repeater
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Ivy.Fifo (Word takeOne line)

def pending (b : Bool) (v : Nibble) : Nibble := if v=15 ∧ b=false then 13 else v
def restore (v : Nibble) : Nibble := if v=13 then 15 else v
def here (f : Feed) (m : Mask) (r : Active) (k : Nat) :=
  pending (m k) (position f r k)
def apply (f : Feed) (m : Mask) (k : Nat) (i : Nibble) :=
  phase (pending (m (k+1)) (table f k (restore (value i))))

set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

variable {f : Feed} {m : Mask} {r : Active} {k : Nat}

theorem next (f : Feed) (r : Active) (k : Nat) :
    queue f r (k+1)=takeOne (instruction f k) (queue f r k) := by
  rw [queue,queue,instruction]
  by_cases b : k%13=12
  · rw [if_neg (by omega),show (k+1)%13=0 by omega,show (k+1)/13=k/13+1 by omega,
      state,b,content,if_pos rfl]
    exact (closes _ _).2
  rw [show (k+1)/13=k/13 by omega,show (k+1)%13=k%13+1 by omega]
  exact (by decide +kernel : ∀o : Op,∀a : Active,∀t : Fin 12,
    content o a (t.val+1)=takeOne (if t.val=0 then letter o else []) (content o a t.val)) _ _
      ⟨k%13,by omega⟩

theorem remains (h : queue f r k=[]) (j : Nat) (l : k≤j) : queue f r j=[] := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le l
  induction s with
  | zero => exact h
  | succ s ih => rw [←Nat.add_assoc,next,ih (by omega),takeOne]

theorem simulates (p : CTS.Program) (g : ∀k,HiddenTile.Ivy.Fifo.table p k=instruction f k)
    (r : Active) (k : Nat) : queue f r k=line p (tape r) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [next,ih,HiddenTile.Ivy.Fifo.tick,g]

theorem step (f : Feed) (r : Active) (k : Nat) :
    table f k (position f r k)=position f r (k+1) := by
  rw [table,position,position]
  by_cases b : k%13=12
  · rw [if_neg (by omega),if_pos b,show (k+1)%13=0 by omega,
      show (k+1)/13=k/13+1 by omega,state,b,stage]
    exact (closes _ _).1
  rw [show (k+1)/13=k/13 by omega,show (k+1)%13=k%13+1 by omega,if_neg b]
  by_cases a : k%13=0
  · rw [if_pos a,a,stage,stage]
  rw [if_neg a]
  obtain ⟨t,e⟩ := Nat.exists_eq_succ_of_ne_zero a
  rw [e,stage]

theorem displayState (f : Feed) (m : Mask) (r : Active) (k : Nat) :
    restore (here f m r k)=position f r k ∧
    readWord (f (k/13)) (k%13) (here f m r k)=queue f r k ∧
    (here f m r k=15 ↔ queue f r k=[] ∧ m k=true) ∧
    (here f m r k=13 ↔ queue f r k=[] ∧ m k=false) ∧
    (here f m r k=14 ↔ (queue f r k).head?=some false) ∧
    (queue f r k).length≤25 := by
  have h := checked (f (k/13)) (state f r (k/13)) ⟨k%13,by omega⟩
  change readWord _ _ (position f r k)=queue f r k ∧
    (position f r k=15 ↔ queue f r k=[]) ∧
    (position f r k=14 ↔ (queue f r k).head?=some false) ∧
    position f r k≠13 ∧ (queue f r k).length≤25 at h
  obtain ⟨d,e,z,v,l⟩ := h
  by_cases a : position f r k=15
  · have c := e.mp a
    cases u : m k <;> simp [here,pending,restore,c,u,a,readWord]
  have c := mt e.mpr a
  simp [here,pending,restore,v,d,a,c,z,l]

theorem advances (f : Feed) (m : Mask) (r : Active) (k : Nat) :
    apply f m k (phase (here f m r k))=phase (here f m r (k+1)) := by
  rw [apply,inverse,(displayState f m r k).1,step]
  rfl

theorem hit (f : Feed) (m : Mask) (r : Active) (k : Nat) :
    here f m r k=15 ↔ queue f r k=[] ∧ m k=true := (displayState f m r k).2.2.1

theorem saved (f : Feed) (m : Mask) (r : Active) (k : Nat) :
    here f m r k=13 ↔ queue f r k=[] ∧ m k=false := (displayState f m r k).2.2.2.1

theorem recover (h : queue f r k=[]) (fired : Nibble) (e : fired=13 ∨ fired=15) :
    apply f m k (phase fired)=phase (here f m r (k+1)) := by
  have a : position f r k=15 :=
    (checked (f (k/13)) (state f r (k/13)) ⟨k%13,by omega⟩).2.1.mpr h
  rw [←advances,apply,apply,inverse,inverse,(displayState _ _ _ _).1,a]
  rcases e with e|e <;> rw [e] <;> rfl

end Rule30.TagRelay.Apex.Repeater
