import Rule30.WatchHeadChipDeck

/-! Three opcode fields encode a truth table. Three data fields
contain the same chosen bit in fixed orientations. The tempo of
every next instruction is set by the preceding computed value. -/
namespace Rule30.HeadChip
open Packet Plan.Packed Ruler
open HeadLift (Rail Quiet)

structure Job where
  table : Fin 16
  data : Bool
  deriving DecidableEq, Repr

def Job.act (u : Job) (q : Bool) := u.table.val.testBit (q.toNat+2*u.data.toNat)

def code (f : Fin 16) : Mode × Mode × Mode :=
  match f.val with
  | 0 => (.both,.hold,.both)
  | 1 => (.hold,.invert,.both)
  | 2 => (.hold,.hold,.both)
  | 3 => (.both,.invert,.both)
  | 4 => (.both,.hold,.equal)
  | 5 => (.hold,.hold,.invert)
  | 6 => (.hold,.hold,.equal)
  | 7 => (.both,.hold,.invert)
  | 8 => (.both,.hold,.hold)
  | 9 => (.hold,.invert,.equal)
  | 10 => (.hold,.hold,.hold)
  | 11 => (.both,.invert,.equal)
  | 12 => (.both,.both,.equal)
  | 13 => (.hold,.both,.invert)
  | 14 => (.hold,.both,.equal)
  | _ => (.both,.both,.invert)

def Job.build (u : Job) (s : Tape) : Tape :=
  put (.op (code u.table).1 u.data)
    (put (.op (code u.table).2.1 (!u.data))
      (put (.op (code u.table).2.2 (!u.data)) (put .pace s)))

theorem compiled (u : Job) (q : Bool) :
    let (a,b,c) := code u.table
    c.act (b.act (a.act q u.data) (!u.data)) (!u.data)=u.act q := by
  rcases u with ⟨f,d⟩
  decide +revert +kernel

/-- The three gate cards always take 510 ticks. -/
theorem execute (u : Job) {x : Row} {j : Int} {q : Bool} {s : Tape}
    (h : Live x j q (u.build s)) :
    Live (frame x 510) (j-729) (u.act q) (put .pace s) := by
  have e := h.pop.pop.pop
  simp only [Job.build,Card.duration,Card.act,Card.width,←add] at e
  have c := compiled u q
  simp only at c
  rw [show j-↑(243:Nat)-↑(243:Nat)-↑(243:Nat)=j-729 by omega,c] at e
  exact e

def cost (b : Bool) : Nat := if b then 668 else 683

theorem timed (u : Job) {x : Row} {j : Int} {q : Bool} {s : Tape}
    (h : Live x j q (u.build s)) :
    Live (frame x (cost (u.act q))) (j-962) (u.act q) s := by
  have e := (execute u h).pop
  rw [←add,show j-729-↑Card.pace.width=j-962 by change j-729-↑(233:Nat)=_;omega,
      show 510+Card.pace.duration (u.act q)=cost (u.act q) by cases u.act q <;> rfl] at e
  exact e

abbrev Program := List Job

def load : Program → Tape → Tape
  | [],s => s
  | u::us,s => u.build (load us s)

def answer (q : Bool) : Program → Bool
  | [] => q
  | u::us => answer (u.act q) us

def elapsed (q : Bool) : Program → Nat
  | [] => 0
  | u::us => cost (u.act q) + elapsed (u.act q) us

def highs (q : Bool) : Program → Nat
  | [] => 0
  | u::us => (u.act q).toNat + highs (u.act q) us

theorem count (q : Bool) (us : Program) :
    elapsed q us + 15 * highs q us = 683 * us.length ∧
    668*us.length≤elapsed q us := by
  induction us generalizing q with
  | nil => decide +revert
  | cons u us ih =>
    have i := ih (u.act q)
    rw [elapsed,highs,List.length_cons]
    cases g : u.act q <;> rw [g] at i <;> simp [cost] <;> omega

theorem carry (us : Program) {x : Row} {j : Int} {q : Bool} {s : Tape}
    (h : Live x j q (load us s)) :
    Live (frame x (elapsed q us)) (j-962*↑us.length) (answer q us) s := by
  induction us generalizing x j q with
  | nil => simpa [elapsed,answer,origin] using h
  | cons u us ih =>
    rw [load] at h
    rw [elapsed,add,answer,List.length_cons,
      show j-962*↑(us.length+1:Nat)=j-962-962*↑us.length by omega]
    exact ih (timed u h)

theorem load_append (us vs : Program) (s : Tape) :
    load (us++vs) s=load us (load vs s) := by
  induction us with
  | nil => rfl
  | cons u us ih => rw [List.cons_append,load,load,ih]

theorem visible (us vs : Program) {x : Row} {j : Int} {q : Bool} {s : Tape}
    (h : Live x j q (load (us++vs) s)) :
    run x (elapsed q us) (j-962*↑us.length+3+↑(elapsed q us))=answer q us ∧
    Deck (frame x (elapsed q us)) (j-962*↑us.length) 8 (load vs s) := by
  rw [load_append] at h
  have e := carry us h
  exact ⟨e.raw,e.2⟩

end Rule30.HeadChip
