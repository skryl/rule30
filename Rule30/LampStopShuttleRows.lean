import Rule30.LampStopShuttleReady

/-!
Three simultaneous rows, at ages 0, 10 and 60. Each raw record,
including its zero padding, uses distinct cells of one packet.
The all-zero input record is retained. Later vacant slots disappear.
-/
namespace Rule30.LampStop.Shuttle
open Packet TritLatch TrackSpool DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4000

def pins (e : Nat) : List (Fin 206) :=
  if e=0 then [0,1,2,3,5,6,7,90] else
  if e=1 then [0,90,2,3,5,7,8,11] else
  [7,52,79,91,93,94,95,99,100,101,114,88,115,119,120,121,
   128,129,89,130,131,133,134,135,139,140,141,90,148,149,153,154,155,168,169,173]

def trace (f : Fin 206 → Bool) (e : Nat) :=
  let v := (pins e).map f
  if e=0 then v else Window.trim v

def slice (y : Row) (m k e : Nat) := trace (fun i => y (port m k e+↑i.val)) e

def pickup (y : Row) (m k e : Nat) : Nat → Word
  | 0 => []
  | n+1 => slice y m k e ++ pickup y m (k+1) e n

def projection (y : Row) (m l e : Nat) : Window.Config :=
  ⟨Weave.slot (phase y m e),pickup y m 0 e (2*(l+1))⟩

def message (e : Nat) (b : Bool) : Word :=
  if e=0 then ticket b else
  if b then (if e=1 then Weave.letter true else Weave.middle (table.write true true)) else []

theorem distinct (e : Nat) : (pins e).Nodup ∧ (186:Fin 206)∉pins e := by
  unfold pins
  split <;> (try split) <;> decide +kernel

private theorem chart : ∀ e : Fin 3,∀ b : Bool,
    trace (fun i => (evolve (trit.command (command b)) (age e.val)).testBit i.val) e.val=
      message e.val b := by decide +kernel

variable {x : Row} {m k : Nat} {w : Word} {b : Bool}

theorem rowSlot (h : Has x (anchor m k) 326 (trit.command (command b))) (e : Nat)
    (he : e≤2) : slice (run x (age e)) m k e=message e b := by
  rw [slice,←chart ⟨e,by omega⟩ b]
  exact congrArg (fun f => trace f e) (funext fun i => (shown h e i.val i.isLt).symm)

theorem Ready.slots (h : Ready x m k w) (e : Nat) (he : e≤2) :
    pickup (run x (age e)) m k e w.length=w.flatMap (message e) := by
  induction w generalizing k with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons,pickup,rowSlot h.first e he,ih h.rest,List.flatMap_cons]

theorem primary (w : Word) :
    w.flatMap (message 1)=Weave.input (Lanes.ones (w.count true)) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.flatMap_cons,ih]
    cases b
    · rw [List.count_cons_of_ne (by decide : false≠true)]
      rfl
    rw [List.count_cons_self]
    rfl

theorem secondary (w : Word) :
    w.flatMap (message 2)=Weave.middle ((Lanes.ones (w.count true)).flatMap (table.write true)) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.flatMap_cons,ih]
    cases b
    · rw [List.count_cons_of_ne (by decide : false≠true)]
      rfl
    rw [List.count_cons_self,show Lanes.ones (w.count true+1)=true::Lanes.ones (w.count true)
      from rfl,List.flatMap_cons,Weave.middle,Weave.middle,List.flatMap_append]
    rfl

theorem early (bs : Word) (h : Ready x m 0 (stream bs)) (e : Nat) (he : e≤2) :
    projection (run x (age e)) m bs.length e=Code.epoch (source bs) e := by
  have u : phase (run x (age e)) m e=true := headPhase h e
  rw [projection,u,←length,h.slots e he]
  rcases show e=0 ∨ e=1 ∨ e=2 by omega with rfl|rfl|rfl
  · rfl
  · rw [first,primary,count]
    rfl
  rw [second,secondary,count]
  rfl

end Rule30.LampStop.Shuttle
