import Rule30.PentaTollEyeAlarm

/-! A four-packet header emits up to two bits at a single
fixed site while preserving the entire pair and western tape. -/
namespace Rule30.Penta.Toll.Swift
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Chart (Pair)
open Packet Plan.Packed
set_option Elab.async false

inductive Key
  | drop | branch | burst | low | idle | last
  deriving DecidableEq

namespace Key

def code : Key → Nat
  | .drop => 283937
  | .branch => 131186
  | .burst => 165060
  | .low => 140420
  | .idle => 148921
  | .last => 165060

def addr (k : Key) (p : Pair) :=
  match k with
  | .drop | .branch | .burst => Eye.state p.1 p.2
  | _ => Station.Mode.low.addr p

def seq (k : Key) := [k.code,140453,140453,140453]

def row : Key → List Five.State
  | .drop => [3,0,1,2]
  | .branch => [3,1,0,2]
  | .burst => [0,2,1,3]
  | .low => [3,2,0,1]
  | .idle => [2,0,3,1]
  | .last => [0,2,1,3]

def index : Key → Nat
  | .drop => 0
  | .branch => 1
  | .burst => 2
  | .low => 3
  | .idle => 4
  | .last => 5

def result (k : Key) (p : Pair) := k.row[Chart.index p]!

def plan (k : Key) (p : Pair) : Dense.Steps := [
  [(10,"13333"),(10,"33313"),(12,"13333"),(12,"33133")],
  [(8,"13333"),(8,"13333"),(8,"13333"),(10,"31333")],
  [(9,"13333"),(9,"13333"),(10,"13333"),(10,"33313")],
  [(8,"13333"),(7,"13333"),(6,"31333"),(9,"31333")],
  [(7,"13333"),(6,"13333"),(9,"31333"),(8,"13333")],
  [(8,"13333"),(9,"13333"),(10,"13333"),(10,"33313")],
  [(9,"13333"),(12,"13333"),(11,"33331"),(11,"33313")],
  [(8,"13333"),(6,"13333"),(7,"31333"),(9,"13333")],
  [(9,"13333"),(8,"31333"),(8,"13333"),(10,"31333")],
  [(7,"13333"),(9,"13333"),(10,"13333"),(10,"33133")],
  [(8,"13333"),(8,"13333"),(10,"31333"),(10,"33313")],
  [(7,"13333"),(9,"31333"),(9,"13333"),(8,"13333")],
  [(10,"33313"),(10,"13333"),(12,"13333"),(12,"33133")],
  [(10,"31333"),(11,"13333"),(12,"31333"),(10,"13333")],
  [(9,"13333"),(8,"13333"),(8,"13333"),(10,"31333")],
  [(8,"13333"),(9,"13333"),(10,"13333"),(10,"33313")],
  [(5,"13333"),(6,"13333"),(6,"33331"),(9,"31333")],
  [(10,"31333"),(8,"13333"),(8,"13333"),(10,"31333")],
  [(7,"1133113"),(9,"31333"),(9,"13333"),(8,"13333")],
  [(8,"13333"),(9,"31333"),(10,"13333"),(10,"33313")],
  [(9,"13333"),(8,"31333"),(8,"13333"),(10,"31333")],
  [(12,"31333"),(14,"33313"),(13,"31333"),(10,"13333")],
  [(8,"13333"),(8,"13333"),(10,"31333"),(10,"33313")],
  [(7,"13333"),(9,"31333"),(9,"13333"),(8,"13333")]][4*k.index+Chart.index p]!

def early (k : Key) (p : Pair) : Bool :=
  match k with
  | drop | branch => false
  | low => true
  | idle => !p.2
  | burst | last => p.2

def late (k : Key) (p : Pair) : Bool :=
  match k with
  | drop | idle => false
  | branch => p.2 && p.1
  | low => p.2 && !p.1
  | burst | last => p.2

def packed (k : Key) (p : Pair) := join 1 19 k.code (Five.packet (k.addr p))

theorem safe (k : Key) : k.seq.all Dense.safe=true := by
  cases k <;> decide +kernel

theorem codeSafe (k : Key) : Dense.safe k.code=true := by
  have e := k.safe
  rw [seq,List.all_cons,Bool.and_eq_true] at e
  exact e.1

set_option maxHeartbeats 3000000 in
theorem checked (k : Key) (p : Pair) :
    Five.check (k.result p) k.seq (k.plan p) 8 (Five.packet (k.addr p))=true := by
  rcases p with ⟨_|_,_|_⟩ <;> cases k <;> decide +kernel

theorem raw (k : Key) (p : Pair) :
    (evolve (k.packed p) 5).testBit 13=k.early p ∧
    (evolve (k.packed p) 8).testBit 10=k.late p := by
  rcases p with ⟨_|_,_|_⟩ <;> cases k <;> decide +kernel

variable {x y : Row} {k : Key} {p : Pair}

theorem read (e : Five.Held x (Dense.load k.seq y) (k.addr p)) :
    run x 5 (-1)=k.early p ∧ run x 8 (-1)=k.late p := by
  have a := Routing.Op.readied (y:=Dense.load [140453,140453,140453] y)
    (Dense.shielded k.codeSafe) e.base
  have b : Has x (-19) 19 k.code := a.1
  have c := b.append (m:=8) e.data
  have u := c.after (m:=14) 5 (by decide)
  have v := c.after (m:=11) 8 (by decide)
  exact ⟨(u 13 (by decide)).symm.trans (k.raw p).1,(v 10 (by decide)).symm.trans (k.raw p).2⟩

theorem through (e : Five.Held x (Dense.load k.seq y) (k.addr p)) :
    Five.Held (Recurrent.frame x 4) y (k.result p) :=
  Five.run_all (s:=k.result p) (qs:=k.seq) (ps:=k.plan p) k.safe e.base e.data (k.checked p)

end Key
end Rule30.Penta.Toll.Swift
