import Rule30.CyclicScanShuttleDual

/-! Both displayed blocks can be exchanged when the second stored bit is
low. Exchanging the whole three-letter block or changing only its first
cell has the same effect on the entire later register trajectory. -/
namespace Rule30.CyclicScan.Shuttle.Dual
open ForwardLoom.Braid HiddenTile
open Two.Feedback Two.Feedback.Control
open Twin (Bits Update after)
open Routing (Op)
open Routing.Op (LeftEq Pins preserve readied)
open Packet (Has)
open Plan.Packed (pack pack_lt pack_bit join)
set_option Elab.async false

def editAt (x : Row) (j : Int) (full : Bool) : Row := fun i =>
  if i=j ∨ (full=true ∧ i=j+2) then !x i else x i
def mask (full : Bool) := if full then 5 else 1
def extras (z w : Bits) := 6+Holly.width (phase w)-width z
def sends (z w : Bits) (u : Nat) :=
  Twin.check rise (width z) (Holly.width (phase w)) u (Holly.data (phase w)) (extras z w)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem sendTest : ∀a b : Bool,
    sends (a,b) (a,b) (word (a,b))=true ∧
    sends (a,false) (!a,false) (word (a,false) ^^^ mask b)=true := by decide +kernel

variable {x y : Row} {z w : Bits} {u : Nat}

theorem launch (l : LeftEq x (rise.load y)) (h : Has x 0 (width z) u) (q : sends z w u=true) :
    Holly.Held (after x 18 (-12)) y (phase w) := by
  obtain ⟨a,g⟩ := readied riseSafe l
  rw [show after x 18 (-12)=rise.turn x from (Twin.turn rise x (-12) (by decide)).symm]
  have f : width z≤6+Holly.width (phase w) :=
    (show ∀i j k t : Bool,width (i,j)≤6+Holly.width (phase (k,t)) by decide) z.1 z.2 w.1 w.2
  have e : rise.width+(width z+extras z w)-2*rise.ticks=Holly.width (phase w) := by
    change 30+(width z+extras z w)-2*18=Holly.width (phase w)
    unfold extras
    omega
  refine ⟨g,Relay.act (k:=extras z w) a h ?_ (Twin.tested e q)⟩
  change Holly.width (phase w)+2*18≤30+(width z+extras z w)
  unfold extras
  omega

theorem Written.start (h : Written x (rise.load y) z) :
    Holly.Held (after x 18 (-12)) y (phase z) :=
  launch (z:=z) (w:=z) h.base h.body (sendTest z.1 z.2).1

theorem Written.adjust {a : Bool} (h : Written x (rise.load y) (a,false)) (full : Bool) :
    Holly.Held (after (editAt x 0 full) 18 (-12)) y (phase (!a,false)) := by
  refine launch (z:=(a,false)) (w:=(!a,false)) ?_ ?_ (sendTest a full).2
  · intro i u
    rw [editAt,if_neg (by omega)]
    exact h.base _ u
  intro i l
  have q : ∀b c : Bool,∀j : Fin 8,
      (word (b,false) ^^^ mask c).testBit j.val=
      if j.val=0 ∨ (c=true ∧ j.val=2) then !(word (b,false)).testBit j.val
      else (word (b,false)).testBit j.val := by decide +kernel
  have r : width (a,false)≤8 := by cases a <;> decide
  rw [q a full ⟨i,by omega⟩]
  simp only [h.body _ l,editAt,show (0:Int)+↑i=0 ↔ i=0 by omega,
    show (0:Int)+↑i=0+2 ↔ i=2 by omega]

def wire (y : Row) := rise.load (flight 95 (land.load y))
def back (x : Row) := after x 12901 73

theorem reverse (h : Holly.Held (after x 18 (-12)) (flight 95 (land.load y)) (phase z)) :
    Twin.Station (back x) y z := by
  have u := recover (z:=z) (fly (d:=95) h)
  rw [Twin.combine,Twin.combine] at u
  exact u

theorem Written.forward (h : Written x (wire y) z) :
    Twin.Station (back x) y z :=
  reverse (Written.start (y:=flight 95 (land.load y)) h)

theorem Written.changed {a : Bool} (h : Written x (wire y) (a,false)) (full : Bool) :
    Twin.Station (back (editAt x 0 full)) y (!a,false) :=
  reverse (Written.adjust (y:=flight 95 (land.load y)) h full)

end Rule30.CyclicScan.Shuttle.Dual
