import Rule30.TwoSixValveCursorLayout

/-!
The next command is a pair of a destination label and an arithmetic
mode. Prepare both alternatives before sampling. The only selector
is a raw Rule 30 bit at the stored contact's stationary site.
-/
namespace Rule30.Two.Six.Valve.Cursor
open Ray (Table Label)
open Ray.Field (Board)
open Log (Entry)
open Relay (Port Stage station)

variable {m : Nat}

abbrev Command (m : Nat) := Label m × Mode

structure Options (m : Nat) where
  low : Command m
  high : Command m

def Options.pick (x : Options m) (b : Bool) := if b then x.high else x.low

def command (p : Table m) (j : Label m) (v : Port) (b : Bool) : Command m :=
  let x := Echo.polarity v ^^ b
  let y := v.hi || (v.mi ^^ x)
  choose j (p j) (if Ray.selects (p j) then x else y)

def options (p : Table m) (j : Label m) (v : Port) : Options m :=
  ⟨command p j v false,command p j v true⟩

theorem selection (p : Table m) (j : Label m) (v : Port) (b : Bool) :
    (options p j v).pick b=command p j v b := by cases b <;> rfl

structure Ticket (m : Nat) where
  context : Echo.Context
  delay : Nat
  first : Nat
  width : Nat
  choices : Options m

def prepare (p : Table m) (c : Layout m) (q : Stage) : Ticket m :=
  ⟨Echo.context q,Echo.time q.out,c.first,c.width,options p c.command.1 q.out⟩

def Ticket.sample (t : Ticket m) (s : Board) := run s.row t.delay t.context.site

def Ticket.update (t : Ticket m) (s : Board) : Layout m :=
  ⟨t.first+t.width+1,t.width+1,t.choices.pick (t.sample s)⟩

def Ticket.resume (t : Ticket m) (s : Board) :=
  let u := t.context
  let b := Relay.closeAt s u.start u.mi u.hi
  flow b u.offset (t.first+1) u.mode u.previous u.next u.remain

theorem prepare_same (p : Table m) (c : Layout m) (q : Stage) (e : Bool) :
    (prepare p c q).sample (q.out.input e)=Echo.sample q.out e ∧
    (prepare p c q).resume (q.out.input e)=finish q c.first e := ⟨rfl,rfl⟩

variable {s : Board} {c : Layout m} {p : Table m} {z : Entry m}

private theorem candidate {v : Port} {u : Entry m} {e : Bool}
    (p : Table m) (g : Echo.Correct (Echo.flags v e) u) :
    (options p u.1 v).pick (Echo.sample v e)=select u.1 (data u.2 0) (p u.1) := by
  have f := g (Ray.selects (p u.1))
  simp only [Echo.Flags.get,Echo.flags,Echo.read] at f
  rw [selection,command,f,Valve.selection]

theorem Fits.decision (h : Fits c s p z) (e : Bool) :
    let u := Relay.next p z e
    let r := (station s).out
    (options p c.command.1 r).pick (Echo.sample r e)=select u.1 (data u.2 0) (p u.1) := by
  have a : c.command.1=(Relay.next p z e).1 := by rw [h.move];rfl
  dsimp only
  rw [a]
  exact candidate p (Echo.correct h.active e)

theorem Fits.update (h : Fits c s p z) (e : Bool) :
    let q := c.issue s
    let t := prepare p c q
    let u := q.out.input e
    t.resume u=Relay.step s e ∧ Fits (t.update u) (Relay.step s e) p (Relay.next p z e) := by
  dsimp only
  rw [h.issue]
  have f := h.progress e
  have g : (Relay.next p z e).2.length=c.width+1 := by
    have a (xs : List Nat) : (Relay.modify e xs).length=xs.length := by cases xs <;> rfl
    simp only [Relay.next,Relay.adjust,Finite.step,a,Six.length,h.width]
  have l := prepare_same p c (station s) e
  rw [l.2,Ticket.update,l.1]
  simp only [prepare]
  refine ⟨f.1,((Relay.cycle h.active).feedback e).1,f.2.symm,g.symm,?_⟩
  have b := h.decision e
  dsimp only at b ⊢
  exact b

theorem Fits.increase (h : Fits c s p z) (e : Bool) :
    let q := c.issue s
    let t := prepare p c q
    let d := t.update (q.out.input e)
    c.count<d.count ∧ c.width<d.width ∧
      ∃ j, t.delay≤j ∧ t.resume (q.out.input e)=(q.out.input e).after j := by
  dsimp only
  refine ⟨by simp only [Ticket.update,prepare,Layout.first];omega,
    Nat.lt_succ_self _,?_⟩
  rw [(h.update e).1,h.issue]
  simp only [prepare]
  exact Echo.early h.active e

end Rule30.Two.Six.Valve.Cursor
