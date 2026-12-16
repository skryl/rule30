import Rule30.QueueDialSurgeResult
import Rule30.QueueVetoCompare

/-! The terminating Duet pin has ten western neighbors 391. Five ticks suffice to isolate any eastern continuation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Lead
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base same)
open Flare.Focus.Path (state live plus successor)
open Binary (age parse Move elapsed)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
set_option maxRecDepth 4096

open ForwardLoom.Bobbin (X Y source)
open ForwardLoom.Bobbin.Fifo (letters children)
open ForwardLoom.Bobbin.Fifo.Depth (tree)
open Copper.Loom (joined)
open Seal (Layout)
open Flare.Mill.Socket (deadline)
local notation "bob" => ForwardLoom.Bobbin.source
local notation "steps" => HiddenTile.Ivy.Fifo.line bob
local notation "loadXY" => ForwardLoom.Bobbin.Fifo.load
set_option maxHeartbeats 500000

open Flare (back pass)
open Center.Reverse (word)
set_option maxRecDepth 6000


open CyclicScan
open Packet (Has)
open QueueVeto.Compare (Pairs)


def rail (j : Int) : Row := fun i => (391:Nat).testBit (i-(j-10)).toNat
def floorAt (j : Int) : Row := fun i =>
  if i+5<j-9 then Flare.bit (18+(i+5-(j-9))) else false
def port (j : Int) := Copper.stitch (rail j) (floorAt j) (j-10) 5
def Entry (x : Row) (j : Int) (e : Bool) := (∀i<j,x i=port j i) ∧ x j=e

theorem endLow (j : Int) : port j (j-1)=false := by
  rw [port,Copper.upper _ _ _ _ _ (by omega),rail,show (j-1-(j-10)).toNat=9 by omega]
  decide

variable {x y : Row} {j : Int} {e : Bool}

theorem accept (h : Vote.Ready x j (port j) e) : Entry x j e := by
  refine ⟨?_,h.2.2⟩
  intro i b
  by_cases r : i=j-1
  · rw [r,h.2.1,endLow]
  exact h.1 i (by omega)

theorem switch (h : Entry x j e) : Entry (Flare.Copy.flip x j) j (!e) := by
  refine ⟨?_,by simp [Flare.Copy.flip,h.2]⟩
  intro i b
  rw [Flare.Copy.flip,if_neg (by omega),h.1 _ b]

private theorem half (h : ∀i<j,x i=y i) (t : Nat) (z : Int) (l : z+↑t<j) :
    run x t z=run y t z := by
  induction t generalizing z with
  | zero => exact h _ (by omega)
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem lower (h : Entry x j e) (z : Int) (l : z<j-5) :
    run x 5 z=if z<j-9 then Flare.bit (18+(z-(j-9))) else false := by
  have a : frame (port j) 5 (z-5)=floorAt j (z-5) :=
    Copper.lower _ _ _ _ _ (by omega)
  rw [frame,floorAt,show z-5+↑(5:Nat)=z by omega,Int.sub_add_cancel] at a
  rw [half h.1 5 _ (by omega),a]

theorem field (h : Entry x j e) : Base (run x 5) (j-9) 18 := by
  intro z l
  rw [lower h _ (by omega),if_pos l]

def output (b : Bool) (u : Nat) := Packet.evolve (Plan.Packed.join 1 10 391 (b.toNat+2*u)) 5

theorem gate (h : Entry x j e) :
    ∃u : Fin 128,Has (run x 5) (j-5) 8 (output e u.val) := by
  have m : Has x (j-10) 10 391 := by
    intro i l
    rw [h.1 _ (by omega),port,Copper.upper _ _ _ _ _ (by omega),rail,
        show (j-10+↑i-(j-10)).toNat=i by omega]
  let u : Fin 128 := ⟨Center.Reverse.word x (j+1) 7,Center.Reverse.short ..⟩
  have n : Has x (j-10+↑(10:Nat)) 8 (e.toNat+2*u.val) := by
    rw [show j-10+↑(10:Nat)=j by omega,←h.2]
    intro i l
    exact Center.word_bit x j (n:=8) l
  have a := (m.append n).after 5 (m:=8) (by decide)
  rw [show j-10+↑(5:Nat)=j-5 by omega] at a
  exact ⟨u,a⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Lead
