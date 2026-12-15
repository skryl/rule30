import Rule30.TwoSixValveEchoFast

/-!
The handoff retains no copy of the old board and no edit bit.
Only the current row and a small context are passed on. The
branch display also works directly from the forwarded flags.
-/
namespace Rule30.Two.Six.Valve.Echo
open Relay (Port Stage)
open Ray (Table)
open Ray.Field (Board)
open Log (Entry)

structure Context where
  site : Int
  start : Nat
  mi : Bool
  hi : Bool
  offset : Nat
  mode : Mode
  previous : Nat
  next : Nat
  remain : Nat

def context (q : Stage) : Context :=
  ⟨place q.out,q.out.start,q.out.mi,q.out.hi,q.offset,q.mode,q.previous,q.next,q.remain⟩

def Context.get (u : Context) (s : Board) : Flags :=
  let a := mask s.row u.site ^^ run s.row (delay s.row u.site) u.site
  ⟨a,u.hi || (u.mi ^^ a)⟩

def Context.run (u : Context) (s : Board) :=
  let t := Relay.closeAt s u.start u.mi u.hi
  Engine.mk (ALU.flow t u.offset u.mode u.previous u.next u.remain) (u.get s)

theorem independent (q : Stage) (e : Bool) :
    issue q e=(context q).run (q.out.input e) := by
  obtain ⟨a,b⟩ := control q.out e
  simp only [issue,context,Context.run,Context.get,a,b,flags,read,sample,Stage.run,Port.finish]

variable {m : Nat} {v : Engine} {p : Table m} {z : Entry m}

def label (v : Engine) (m : Nat) :=
  let w := Log.current v.board (Ray.ROM.length m) m
  let op := Ray.ROM.decode v.board.read m w.1
  (choose w.1 op (v.saved.get (Ray.selects op))).1

def date (v : Engine) :=
  let m := Log.arity v.board
  let o := Ray.ROM.length m
  Rail.Early.wait v.board (Log.address o (Log.limit v.board o)) (label v m)

theorem Valid.label (h : Valid v p z) : Echo.label v m=(Finite.step p z).1 := by
  simp only [Echo.label,h.active.ready.data.read,h.active.ready.table,h.saved _,selection,
    Finite.step]

theorem Valid.same_date (h : Valid v p z) : date v=Rail.Early.announce v.board := by
  obtain ⟨_,_,t⟩ := h.active.ready.data.old
  rw [Rail.Early.local_choice h.active.ready t,date,h.active.ready.arity,t.limit,h.label]

theorem Valid.emission (h : Valid v p z) :
    let o := Ray.ROM.length m
    let j := Log.limit v.board o
    let f := Log.cell (v.board.after (date v)) o
    0<date v ∧ f j=6 ∧ Pilot.Cone.label m f j=Echo.label v m := by
  obtain ⟨_,_,t⟩ := h.active.ready.data.old
  dsimp only
  rw [date,h.active.ready.arity,t.limit]
  have a := Rail.Early.limits t (Echo.label v m)
  refine ⟨a.1,Rail.Early.marker _ ?_⟩
  exact (Rail.Early.displayed t (Echo.label v m) (fun _ _ => rfl)).2

end Rule30.Two.Six.Valve.Echo
