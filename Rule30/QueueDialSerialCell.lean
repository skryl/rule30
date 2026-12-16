import Rule30.QueueDialWeftResult

/-! An isolated carrier bit can be cleared or set. After 22 more ticks the two continuations have the same contracts as ordinary propagation. -/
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


def Carry (x : Row) (a : Int) (b : Bool) : Prop :=
  if b then PulseAt x a false else ∀t : Nat,Base (run x t) (a+10) (57+39*↑t)

variable {x : Row} {a : Int} {b : Bool}

theorem field (h : Carry x a b) : Base x a 47 := by
  cases b
  · rw [Carry,if_neg (by decide)] at h
    intro i g
    have k := h 0 i (by omega)
    rw [run] at k
    rw [k];exact Flare.same (by omega)
  exact (show PulseAt x a false from h).1

theorem read (h : Carry x a b) (m : Nat) (l : 78≤m) :
    run x (cross m) (a-↑m+↑(cross m))=b := by
  cases b
  · have f := Surge.earlier m l
    rw [Carry,if_neg (by decide)] at h
    rw [h _ _ (by omega)]
    rw [Flare.same (j:=47+40*↑(cross m)-↑m) (by omega)]
    exact Surge.low m l
  exact Surge.high h _ l

theorem shift (h : Carry x a b) (i : Nat) :
    Carry (run x (52*i)) (a-26*↑i) b := by
  cases b
  · rw [Carry,if_neg (by decide)] at h ⊢
    intro t z g
    rw [←run_add,h _ _ (by omega)]
    exact Flare.same (by omega)
  have p := (show PulseAt x a false from h).flight (2*i)
  rw [decide_eq_false (by omega : ¬(2*i)%2=1),Bool.false_xor,
    show 26*(2*i)=52*i by omega,show a-13*↑(2*i:Nat)=a-26*↑i by omega] at p
  exact p

theorem raised {z : Int} (h : Base x (z+50) (59+50)) :
    PulseAt (run (Flare.Copy.flip x z) 22) (z-12) false := by
  have e : Surge.sends 59 22 12=true := by decide +kernel
  have w := (Surge.prepared h).after 22 (m:=66) (by decide)
  have c := Surge.exposed h e
  rw [Flare.Wave,show Flare.center (z-↑(12:Nat)) 0=z-12 by simp [Flare.center]] at c
  refine ⟨c.1,?_⟩
  rw [Flare.Cut.chip w (r:=56) (by omega) (by decide)]
  decide +kernel

theorem lowered (h : PulseAt x a true) (t : Nat) (i : Int) (g : i<a-3) :
    run (Flare.Copy.flip (run x 4) (a-1)) t i=Flare.bit (38+i-(a-9)+39*(4+↑t)) := by
  have v : PulseAt (slide x (a-9)) 9 true := by
    rw [Flare.Cut.PulseAt,slideWord,show 9+(a-9)=a by omega]
    refine ⟨?_,h.2⟩
    intro j r
    rw [slide,h.1 _ (by omega)]
    exact Flare.same (by omega)
  have p : Flare.Cut.cut (slide x (a-9)) true=
      slide (Flare.Copy.flip (run x 4) (a-1)) (a-9) := by
    rw [Flare.Cut.cut,show Flare.Cut.lag true=4 by decide,show Flare.Cut.pin true=8 by decide,slideRun]
    funext j
    simp only [Flare.Copy.flip,slide,show j+(a-9)=a-1 ↔ j=8 by omega]
  rw [←show run (slide (Flare.Copy.flip (run x 4) (a-1)) (a-9)) t (i-(a-9))=
      run (Flare.Copy.flip (run x 4) (a-1)) t i from by rw [slideRun,slide,Int.sub_add_cancel],←p]
  cases t with
  | zero =>
    rw [run,Flare.Cut.west (Flare.Cut.contact v) true _ (by rw [show Flare.Cut.pin true=8 by decide];omega)]
    exact Flare.same (by rw [show Flare.Cut.pin true=8 by decide,show Flare.Cut.lag true=4 by decide];omega)
  | succ t =>
    have y := (Flare.Cut.lock v).keep (by decide) t
    have k := y.1 (i-(a-9)) (by omega)
    rw [show Flare.Cut.delay true=1 by decide,show Flare.Cut.phaseAt true=2 by decide,←run_add] at k
    rw [Nat.add_comm] at k
    rw [k];exact Flare.same (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Serial
