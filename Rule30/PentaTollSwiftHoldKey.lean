import Rule30.PentaTollSwiftTurn

/-! Two four-state headers for silent entries to later slots of
a triple. Neither uses packet 2, the alarm address. The first
keeps both output taps dark and the second emits q AND b. -/
namespace Rule30.Penta.Toll.Swift.Hold
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Five (Device Held)
open Chart (Pair Label)
open Station.Mode (left)
open Packet Plan.Packed
set_option Elab.async false

inductive Buffer
  | dark | branch
  deriving DecidableEq

namespace Buffer

def code : Buffer → Nat
  | .dark => 383139
  | .branch => 281871

def addr (k : Buffer) (p : Pair) : Five.State :=
  if k=branch then Station.Mode.high.addr p else Station.Mode.low.addr p

def seq (k : Buffer) := [k.code,140453,140453,140453]
def row : Buffer → List Five.State
  | .dark => [1,4,2,0]
  | .branch => [1,0,2,4]

def result (k : Buffer) (p : Pair) := k.row[Chart.index p]!
def late (k : Buffer) (p : Pair) := k==branch && p.2 && p.1

def plan (k : Buffer) (p : Pair) : Dense.Steps := [
  [(11,"13333"),(11,"33331"),(11,"33313"),(10,"13333")],
  [(12,"31333"),(10,"33133"),(8,"13333"),(8,"13333")],
  [(7,"13333"),(7,"13333"),(6,"31333"),(9,"31333")],
  [(10,"13333"),(8,"13333"),(8,"13333"),(10,"31333")],
  [(10,"13333"),(11,"33331"),(11,"33313"),(10,"13333")],
  [(8,"13333"),(8,"33133"),(8,"13333"),(10,"31333")],
  [(8,"13333"),(7,"13333"),(6,"31333"),(9,"31333")],
  [(10,"31333"),(10,"33133"),(8,"13333"),(8,"13333")]][
    (if k=branch then 4 else 0)+Chart.index p]!

def packed (k : Buffer) (p : Pair) := join 1 19 k.code (Five.packet (k.addr p))

theorem safe (k : Buffer) : k.seq.all Dense.safe=true := by
  cases k <;> decide +kernel

set_option maxHeartbeats 3000000 in
theorem checked (k : Buffer) (p : Pair) :
    Five.check (k.result p) k.seq (k.plan p) 8 (Five.packet (k.addr p))=true := by
  rcases p with ⟨_|_,_|_⟩ <;> cases k <;> decide +kernel

theorem raw (k : Buffer) (p : Pair) :
    (evolve (k.packed p) 5).testBit 13=false ∧
    (evolve (k.packed p) 8).testBit 10=k.late p := by
  rcases p with ⟨_|_,_|_⟩ <;> cases k <;> decide +kernel

variable {x y : Row} {k : Buffer} {p : Pair} {d : Label}

def list (k : Buffer) := k.seq++left.tape
def image (k : Buffer) (p : Pair) := left.action (k.result p)
def table (k : Buffer) (d : Label) := fun s => d (Chart.decode k.image s)
def endTape (k : Buffer) (d : Label) (y : Row) :=
  Splice.Signal.loadMap (k.table d) (Gate.tail (skew (skew (skew y))))

theorem valid (k : Buffer) : Chart.Valid k.image := by
  rintro ⟨_|_,_|_⟩ <;> cases k <;> decide +kernel

theorem header (h : Held x (Dense.load k.list y) (k.addr p)) :
    run x 5 (-1)=false ∧ run x 8 (-1)=k.late p ∧
    Held (Recurrent.frame x 9) y (k.image p) := by
  rw [list,Device.tape_append] at h
  have z := k.safe
  rw [seq,List.all_cons,Bool.and_eq_true] at z
  have a := Routing.Op.readied (y:=Dense.load [140453,140453,140453] (Dense.load left.tape y))
    (Dense.shielded z.1) h.base
  have b : Has x (-19) 19 k.code := a.1
  have c := b.append (m:=8) h.data
  have u := c.after (m:=14) 5 (by decide)
  have v := c.after (m:=11) 8 (by decide)
  have w := Five.run_all (x:=x) (y:=Dense.load left.tape y) (s:=k.result p) (qs:=k.seq)
    (ps:=k.plan p) k.safe h.base h.data (k.checked p)
  have g := left.run w
  rw [←Recurrent.frame_add] at g
  exact ⟨(u 13 (by decide)).symm.trans (k.raw p).1,(v 10 (by decide)).symm.trans (k.raw p).2,g⟩

def slot (k : Buffer) (d : Label) : Slot where
  load y := Dense.load k.list (k.endTape d y)
  guard := by
    intro x y n h
    have t := Dense.pins Gate.pad.safe (skewPins (skewPins (skewPins h)))
    rw [Gate.padCost] at t
    have b : k.list.all Dense.safe=true := by rw [list,List.all_append,k.safe,left.safe];rfl
    have e := Dense.pins b (Gate.protectedMap (k.table d) t)
    rw [show k.list.length=9 by rfl] at e
    rw [show 14912+n=19*9+(190+(19*760+(37+(37+(37+n))))) by omega]
    exact e

theorem carries (k : Buffer) (d : Label) (p : Pair) :
    Carries (k.slot d) (k.addr p) (d p) := by
  intro x y h
  have a := header (k:=k) (p:=p) (y:=k.endTape d y) h
  have q := Splice.Signal.mapRun (f:=k.table d) (y:=Gate.tail (skew (skew (skew y)))) a.2.2
  rw [table,k.valid,frame] at q
  have g := triple (Gate.waitFor q)
  rw [frame,more,more,more] at g
  exact g

theorem lamps (h : Held x ((k.slot d).load y) (k.addr p)) :
    run x 5 (-1)=false ∧ run x 8 (-1)=k.late p := by
  have a := header (k:=k) (p:=p) (y:=k.endTape d y) h
  exact ⟨a.1,a.2.1⟩

end Buffer
end Rule30.Penta.Toll.Swift.Hold
