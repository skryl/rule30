import Rule30.Crossing.Rewrite

/-!
A high write and a low rewrite on the same six rays. The ordinary
trajectory produces both. An arbitrary combination of seven local
diagnostics still gives a valid paired output and the same unread
tape. In particular the two incoming NAND values can be changed by
single-site flips at the first high write and the second low write.
-/
namespace Rule30.PhaseReader.Memory.Route.Double
open Packet Plan.Packed Routing Strip
open Switch (Pair tap)

structure Flips where
  send : Bool := false
  receive : Bool := false
  read : Bool := false
  low : Bool := false
  high : Bool := false
  rewrite : Bool := false
  copy : Bool := false

def clean : Flips := {}

def signal (x : Row) (f : Flips) := Switch.result x f.send f.receive f.read
def wrote (x : Row) (f : Flips) := change (first (signal x f)) f.low f.high
def wroteAgain (x : Row) (f : Flips) := change (second (wrote x f)) f.rewrite f.copy
def out (x : Row) (f : Flips) := finish (wroteAgain x f)

def received (v : Bool) (f : Flips) := Switch.payload v f.send f.receive f.read
def high (v b : Bool) (f : Flips) := b ^^ received v f ^^ f.high
def low (v a b : Bool) (f : Flips) := a ^^ f.low ^^ high v b f ^^ f.rewrite
def answer (v a b : Bool) (f : Flips) := nand (low v a b f) (high v b f)

theorem none (x : Row) : signal x clean = front x 3 := by
  have eq (y : Row) (j : Int) : tap y j false = y := by funext i;simp [tap]
  simp only [signal,clean,Switch.result,Switch.read,Switch.receive,Switch.send,eq,← combine]

theorem compose (x : Row) (a b : Bool) :
    (bridge a b).turn (front x 3) = (command a b).turn x := by
  rw [Connect.turn_eq,Connect.turn_eq,←combine];rfl

theorem compose_gate (x : Row) (a b : Bool) :
    (bridge a b).turn x = gate.turn (first x) := by
  rw [Connect.turn_eq,Connect.turn_eq,first,Connect.local_eq,←combine]
  funext i
  rw [atSite,atSite,atSite]
  change front x 67 (-105+i) = front x 67 (-59+(-46+i))
  congr 1;omega

theorem compose_finish (x : Row) : gate.turn x = finish (second x) := by
  rw [Connect.turn_eq,finish,second,←combine];rfl

theorem unedited (x : Row) (a b : Bool) : out x clean = (command a b).turn x := by
  rw [←compose,compose_gate,compose_finish,out,wroteAgain,wrote,none]
  simp only [clean,unchanged]

variable {x : Row} {a b v : Bool}

theorem prepAt (cmd : (command a b).Present x) (h : Switch.bank x false v) (f : Flips) :
    Switch.bank (prep (signal x f)) a b :=
  let g := changed cmd h f.send f.receive f.read
  preload g.1 g.2

theorem post (cmd : (command a b).Present x) (h : Switch.bank x false v) (f : Flips) :
    Mark (first (signal x f)) a (b ^^ received v f) (suffix b (b ^^ received v f)) :=
  let g := changed cmd h f.send f.receive f.read
  delivered g.1 g.2

theorem confirmed (cmd : (command a b).Present x) (h : Switch.bank x false v) (f : Flips) :
    Mark (wrote x f) (a ^^ f.low) (high v b f) (suffix b (b ^^ received v f)) :=
  (post cmd h f).edit f.low f.high

theorem both (cmd : (command a b).Present x) (h : Switch.bank x false v) (f : Flips) :
    Switch.bank (wrote x f) (a ^^ f.low) (high v b f) ∧
    Switch.bank (wroteAgain x f) (low v a b f) (high v b f ^^ f.copy) :=
  let g := confirmed cmd h f
  ⟨g.packet,rewrite g.next f.rewrite f.copy⟩

theorem emitted (cmd : (command a b).Present x) (h : Switch.bank x false v) (f : Flips) :
    Switch.bank (out x f) false (answer v a b f) :=
  let p := (confirmed cmd h f).present
  let q := Op.Present.other p (y:=wroteAgain x f)
    (fun i hi => (same _ _ _ i hi).symm)
  finish_gate q (both cmd h f).2

theorem restored (cmd : (command a b).Present x) (h : Switch.bank x false v) (f : Flips) :
    Same (out x f) ((command a b).turn x) 0 := by
  have e := protectedBridge a b (launch cmd h) (Switch.clean x f.send f.receive f.read)
  change Same ((bridge a b).turn (front x 3)) ((bridge a b).turn (signal x f)) 0 at e
  rw [compose,compose_gate] at e
  have g := protectedGate (post cmd h f).1 (same _ f.low f.high)
  have p := guard _ _ (confirmed cmd h f).present (same _ f.rewrite f.copy)
  rw [Connect.turn_eq,Connect.turn_eq] at p
  rw [compose_finish,compose_finish] at g
  rw [compose_finish] at e
  intro i hi
  exact (p i hi).symm.trans ((g i hi).symm.trans (e i hi).symm)

theorem head (v a b : Bool) :
    answer v a b clean = nand (a ^^ (b ^^ v)) (b ^^ v) := by
  simp [answer,low,high,received,Switch.payload,clean]

end Rule30.PhaseReader.Memory.Route.Double
