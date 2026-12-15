import Rule30.TwoSixLogStream

/-!
The table is part of the input. A single observation algorithm
recovers its size, contents, label and digits from the current
board alone. It reads the old log in place as the new digits
are written by Rule 30.
-/
namespace Rule30.Two.Six.Log
open Ray (Table)
open Ray.Field (Board)
open Arithmetic (Agree)

def table {m : Nat} (p : Table m) :=
  List.ofFn (fun j : Fin (Ray.ROM.length m) => Ray.ROM.bits p j.val)

def input {m : Nat} (p : Table m) (c : Ray.State m) :=
  bits (table p) (raw (Finite.initial c))

def install {m : Nat} (p : Table m) (c : Ray.State m) := Ray.Field.board (input p c)
def arity (s : Board) := Odometer.first s.read s.width
def dispatch (s : Board) :=
  let m := arity s
  pass (Ray.ROM.decode s.read m) (Ray.ROM.length m) s

def halt (s : Board) :=
  let m := arity s
  let p := Ray.ROM.decode s.read m
  p (current s (Ray.ROM.length m) m).1=.halt

structure Loaded {m : Nat} (s : Board) (p : Table m) (z : Entry m) : Prop where
  rom : Agree (Ray.ROM.length m) s.read (Ray.ROM.bits p)
  data : Ready s (Ray.ROM.length m) z

variable {m : Nat} {p : Table m} {s : Board} {z : Entry m}

theorem header_length (p : Table m) : (table p).length=Ray.ROM.length m := List.length_ofFn

theorem origin (p : Table m) (z : Entry m) (a : valid z) :
    Loaded (setup (table p) (raw z)) p z := by
  have e := written (table p) (nonempty z) a.raw
  rw [header_length] at e
  refine ⟨?_,a,[],closed.empty,e⟩
  intro i l
  rw [header _ (nonempty z) _ (by rw [header_length];exact l)]
  simp only [table,List.getElem_ofFn]

theorem initial (p : Table m) (c : Ray.State m) :
    Loaded (install p c) p (Finite.initial c) := origin _ _ (valid.initial _)

theorem Loaded.arity (h : Loaded s p z) : Log.arity s=m := by
  obtain ⟨w,_,g⟩ := h.data.old
  have b := g.fuel
  unfold address Ray.ROM.length at b
  exact Ray.ROM.header h.rom (by omega)

theorem Loaded.table (h : Loaded s p z) : Ray.ROM.decode s.read m=p := Ray.ROM.recover h.rom

theorem Loaded.dispatch (h : Loaded s p z) :
    Log.dispatch s=pass p (Ray.ROM.length m) s := by
  rw [Log.dispatch,h.arity];simp only [h.table]

theorem Loaded.halt (h : Loaded s p z) : Log.halt s ↔ Finite.stopped p z := by
  rw [Log.halt,h.arity];simp only [h.table,h.data.read,Finite.stopped]

theorem Loaded.sent (h : Loaded s p z) :
    Sent s (Log.dispatch s) (Ray.ROM.length m)
      (payload s (Ray.ROM.length m)) (raw (Finite.step p z)) := by
  rw [h.dispatch];exact h.data.sent _

theorem Loaded.next (h : Loaded s p z) : Loaded (Log.dispatch s) p (Finite.step p z) := by
  refine ⟨?_,by rw [h.dispatch];exact h.data.next _⟩
  intro j l
  rw [h.sent.keep _ (by unfold address;omega),h.rom _ l]

theorem Loaded.positive (h : Loaded s p z) :
    ∃ t, 0<t ∧ Log.dispatch s=s.after t := by
  obtain ⟨t,l,_,u⟩ := h.sent.time
  exact ⟨t,Nat.lt_of_lt_of_le (nonempty _) l,u⟩

theorem Loaded.trajectory (h : Loaded s p z) (n : Nat) :
    Loaded (iterateSource Log.dispatch s n) p (iterateSource (Finite.step p) z n) := by
  induction n generalizing s z with
  | zero => exact h
  | succ n ih => exact ih h.next

theorem record_at (p : Table m) (c : Ray.State m) (n : Nat) :
    let s := iterateSource dispatch (install p c) n
    let v := current s (Ray.ROM.length m) m
    let u := iterateSource (Two.step p) c n
    arity s=m ∧ Ray.ROM.decode s.read m=p ∧ v.1=u.pc ∧
      data v.2=digit (Prime.pack u.x u.y) ∧ v.2.length=c.x+c.y+1+n := by
  have h := (initial p c).trajectory n
  dsimp only
  rw [h.data.read]
  obtain ⟨a,b,_,l⟩ := Finite.record p c n
  exact ⟨h.arity,h.table,a,b,l⟩

theorem correct (p : Table m) (c : Ray.State m) :
    Halts (Two.step p) (Two.stopped p) c ↔
      ∃ n, halt (iterateSource dispatch (install p c) n) := by
  rw [Finite.equivalent]
  exact exists_congr fun n => ((initial p c).trajectory n).halt.symm

end Rule30.Two.Six.Log
