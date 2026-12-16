import Rule30.QueueDialSurgeCross

/-! A single toggle at the selected low generates the first double zero on an otherwise quiet column. The detector samples every tick. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Surge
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

open Tide (Shape Holds Safe next command rank tap gap ray origin)
open Packet (Has evolve agree)


open Flare (Wave site flightTime)

theorem trigger {x : Row} {z p : Int} {t d T D : Nat} {f : Nat → Bool}
    (h : Base x (z+50) (p+50)) (q : sends p t d=true) (b : 65≤z)
    (r : p%143=(38+z+39*↑T)%143) (g : Quiet f)
    (l : (D:Int)=↑T+↑t+17+2*(z-↑d-9)) :
    Hit (splice f (trace (Flare.Copy.flip x z) 2) T) D := by
  have w := exposed h q
  rw [sends] at q
  simp only [Bool.and_eq_true,decide_eq_true_eq] at q
  obtain ⟨⟨⟨u,v,j⟩,_⟩,_⟩ := q
  let n := (z-↑d-9).toNat/13
  have a : z-↑d=Flare.site n := by unfold Flare.site n;omega
  rw [a] at w
  have c (k : Nat) : Wave (run (Flare.Copy.flip x z) (t+k)) (Flare.site n) k := by
    rw [run_add]
    simpa only [Nat.zero_add] using w.run k
  unfold Flare.site at a
  have s : Flare.Mill.Socket.clock D=true := by
    rw [Flare.Mill.Socket.clock,Flare.same (j:=40+39*17) (by omega)]
    decide
  have s' : Flare.Mill.Socket.clock (D-1)=false := by
    rw [Flare.Mill.Socket.clock,Flare.same (j:=40+39*16) (by omega)]
    decide
  refine ⟨?_,?_,s,by omega,s'⟩
  · intro k e
    rw [splice]
    split
    · exact g k
    rw [trace]
    by_cases y : k<T+t
    · have o : Base (Flare.Copy.flip x z) z p := by
        intro i u
        rw [Flare.Copy.flip,if_neg (by omega),h _ (by omega)]
        exact Flare.same (by omega)
      rw [Flare.Cut.baseRun o (k-T) 2 (by omega),Flare.Mill.Socket.clock]
      exact Flare.same (by omega)
    rw [show k-T=t+(k-(T+t)) by omega]
    by_cases m : k=D-1
    · rw [m,s']
      exact Flare.Column.contact (c _) (by unfold Flare.flightTime;omega)
    rw [Flare.Column.incoming (c _) (by unfold Flare.flightTime;omega),Flare.Column.idle,Flare.Mill.Socket.clock]
    exact Flare.same (by unfold Flare.Column.offset Flare.site;omega)
  rw [splice,if_neg (by omega),trace,show D-T=t+(D-(T+t)) by omega]
  exact Flare.Column.contact (c _) (by unfold Flare.flightTime;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Surge
