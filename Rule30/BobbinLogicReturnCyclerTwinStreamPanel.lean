import Rule30.BobbinLogicReturnCyclerTwinStreamCells
import Rule30.BobbinLogicDialCarry

/-! Every conditional text invokes the existing five-way selector
on freshly calculated totals. Other copies retain the entire
updated bank or encode the same total as a unary register. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends)
open Reel (ticks)
open Reel.Dial (Menu)
set_option Elab.async false
set_option maxRecDepth 12000

def translate : Reel.Dial.Form → Cell
  | .literal w => .fixed w
  | .pulse => .count 3
  | .join a b => .join (translate a) (translate b)

theorem translateOK (v : Word) (f : Reel.Dial.Form) :
    material v (translate f)=Reel.Dial.material v.length f := by
  induction f with
  | literal => rfl
  | pulse => rfl
  | join a b ia ib => rw [translate,material,ia,ib,Reel.Dial.material]

def signal (c : Menu) := translate (Reel.Dial.table c)

theorem signalOK (c : Menu) (v : Word) :
    Sends Reel.Dial.enter (material v (signal c)) (Reel.Dial.exit (c (phase v.length)).write)
      (c (phase v.length)).ones := by
  rw [signal,translateOK]
  exact Reel.Dial.post ..

def bridgeTo (p q : Tape) := Cell.fixed (Drift.convert p q [])

theorem bridged {p q : Tape} (v : Word) (a : p.length=q.length) :
    Sends p (material v (bridgeTo p q)) q [] :=
  Drift.realizes _ _ _ a

def select (f : Digit → Tape) :=
  Cell.join (signal (Reel.Dial.prefixes f)) (bridgeTo (Reel.Dial.exit 4) Reel.Dial.enter)

theorem selectOK (f : Digit → Tape) (v : Word) :
    Sends Reel.Dial.enter (material v (select f)) Reel.Dial.enter (f (phase v.length)) := by
  have a : Sends Reel.Dial.enter (material v (signal (Reel.Dial.prefixes f))) (Reel.Dial.exit 4)
      (f (phase v.length)) := signalOK _ _
  have h := a.join (bridged (q:=Reel.Dial.enter) v rfl)
  rw [List.append_nil] at h
  exact h

def enclose (p : Tape) (x : Cell) :=
  Cell.join (.join (bridgeTo Reel.Dial.enter p) x) (bridgeTo p Reel.Dial.enter)

theorem encloseOK {p u : Tape} {x : Cell} {v : Word} (l : p.length=35)
    (a : Sends p (material v x) p u) :
    Sends Reel.Dial.enter (material v (enclose p x)) Reel.Dial.enter u := by
  have e : p.length=Reel.Dial.enter.length := l
  have h := ((bridged v e.symm).join a).join (bridged v e)
  rw [List.nil_append,List.append_nil] at h
  exact h

def preserve := enclose (zeros 35) .live

theorem preserveOK (v : Word) : Sends Reel.Dial.enter (material v preserve) Reel.Dial.enter (bank v) := by
  have i := flip 35 (Or.inl rfl) (invert v)
  rw [twice] at i
  exact encloseOK rfl i

def register (d : Digit) := enclose (Reel.Dial.exit 4)
  (.join (.join (.fixed (Reel.Dial.start d)) (.count 0)) (.fixed (Reel.Dial.finish d)))

theorem registerOK (d : Digit) (v : Word) :
    Sends Reel.Dial.enter (material v (register d)) Reel.Dial.enter (ticks d v.length) := by
  apply encloseOK (p:=Reel.Dial.exit 4) rfl
  exact Reel.Dial.held d v.length

inductive Recipe where
  | text (f : Digit → Tape)
  | copy
  | register (d : Digit)
  | append (a b : Recipe)

def emit (v : Word) : Recipe → Tape
  | .text f => f (phase v.length)
  | .copy => bank v
  | .register d => ticks d v.length
  | .append a b => emit v a++emit v b

def setup : Recipe → Cell
  | .text f => select f
  | .copy => preserve
  | .register d => register d
  | .append a b => .join (setup a) (setup b)

theorem programmed (v : Word) (f : Recipe) :
    Sends Reel.Dial.enter (material v (setup f)) Reel.Dial.enter (emit v f) := by
  induction f with
  | text f => exact selectOK _ _
  | copy => exact preserveOK _
  | register d => exact registerOK _ _
  | append a b ia ib => exact ia.join ib

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel
