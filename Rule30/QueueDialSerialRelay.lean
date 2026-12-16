import Rule30.QueueDialSerialCell

/-! Each 156-tick relay advances 78 sites west. The value before an optional single toggle determines all later output until the next edit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Serial
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open QueueVeto.Compare (Pairs)
open ForwardLoom.Bobbin.Fifo
open QueueVeto.Clash (flatten decode)
local notation "bob" => ForwardLoom.Bobbin.source
local notation "steps" => HiddenTile.Ivy.Fifo.line bob
local notation "sameBits" => QueueVeto.Compare.same
set_option maxRecDepth 12000
set_option maxHeartbeats 150000

open Weft (index rank tape layout row start visit place anchor launch due)
open Weft (gap enough contact cell value altered column meeting)
open Surge (cross)
open Flare.Cut (PulseAt)
open Flare.Mill (slide slideRun slideWord)


variable {x : Row} {a : Int} {b : Bool}

def change (x : Row) (z : Int) (f : Bool) := if f then Flare.Copy.flip x z else x
def cut (x : Row) (a : Int) (f : Bool) := change (run x 134) (a-66) f

theorem high (h : Carry x a b) : run x 134 (a-66)=b := by
  have e := read h 200 (by decide)
  rw [show cross 200=134 by decide +kernel,show a-↑(200:Nat)+↑(134:Nat)=a-66 by omega] at e
  exact e

theorem output (h : Carry x a b) (f : Bool) : cut x a f (a-66)=(b ^^ f) := by
  cases f <;> simp [cut,change,Flare.Copy.flip,high h]

theorem relay (h : Carry x a b) (f : Bool) :
    Carry (run (cut x a f) 22) (a-78) (b ^^ f) := by
  cases f
  · rw [Bool.xor_false,cut,change,if_neg (by decide),←run_add]
    have v := shift h 3
    rw [show a-26*↑(3:Nat)=a-78 by omega] at v
    exact v
  cases b
  · have v : Base (run x 134) (a-66+50) (59+50) := by
      rw [Carry,if_neg (by decide)] at h
      intro i g
      rw [h _ _ (by omega)]
      exact Flare.same (by omega)
    have w := raised v
    rw [show a-66-12=a-78 by omega] at w
    exact w
  have v := (show PulseAt x a false from h).flight 5
  rw [show (false ^^ decide (5%2=1))=true by decide,show 26*5=130 by decide,
    show a-13*↑(5:Nat)=a-65 by omega] at v
  rw [show (true ^^ true)=false by decide,Carry,if_neg (by decide)]
  intro t i g
  rw [cut,change,if_pos rfl,←run_add,show 134=130+4 by decide,run_add x 130 4,
    show a-66=a-65-1 by omega,lowered v _ _ (by omega)]
  exact Flare.same (by omega)

theorem quiet (h : Carry x a b) (f : Bool) (l : 160≤a) (s : Nat)
    (e : (38+a+39*↑s)%143=47) (d : Nat) (v : d<156) :
    (if d<134 then run x d else run (cut x a f) (d-134)) 2=Flare.Mill.Socket.clock (s+d) := by
  rw [Flare.Mill.Socket.clock]
  split
  · rw [Flare.Cut.baseRun (field h) d 2 (by omega)]
    exact Flare.same (by omega)
  have z : Base (cut x a f) (a-134) (47+38*134) := by
    intro i m
    rw [cut,change]
    split
    · rw [Flare.Copy.flip,if_neg (by omega)]
      exact Flare.Cut.baseRun (field h) 134 _ m
    exact Flare.Cut.baseRun (field h) 134 _ m
  rw [Flare.Cut.baseRun z _ _ (by omega)]
  exact Flare.same (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Serial
