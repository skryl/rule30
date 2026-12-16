import Rule30.QueueDialSurgeTable

/-! Physical high and bare low at a responsive point, independent of the eastern continuation. -/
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
variable {x : Row} {a : Int}

theorem stage (h : Flare.Cut.PulseAt x a false) (t : Nat) (l : t≤117) :
    Holds (run x t) (Flare.center a t) (Flare.phase t) (layer t) := by
  induction t with
  | zero =>
    rw [run,show Flare.center a 0=a by simp [Flare.center]]
    exact ⟨h.1,List.mem_singleton.mpr h.2⟩
  | succ t ih =>
    have u := next (ih (by omega)) (checks ⟨t,by omega⟩)
    have d : Flare.center a t-Flare.back (decide (t%2=1))=Flare.center a (t+1) := by
      unfold Flare.center Flare.back
      split <;> rename_i g <;> simp only [decide_eq_true_eq] at g <;> omega
    have p : Flare.phase t+39-Flare.back (decide (t%2=1))=Flare.phase (t+1) := by
      unfold Flare.phase Flare.back
      split <;> rename_i g <;> simp only [decide_eq_true_eq] at g <;> omega
    rw [run,←d,←p]
    exact u

theorem baseHigh (h : Flare.Cut.PulseAt x a false) (d : Nat) (l : d<78) :
    run x (time d) (a-↑(78+d:Nat)+↑(time d))=true := by
  have p := ready ⟨d,l⟩
  have z := stage h (time d) p.1
  have s := List.all_eq_true.mp p.2.2.2.2.2 _ z.2
  have g := p.2.2.1
  dsimp only at s g
  rw [Center.word_bit _ _ p.2.2.2.1] at s
  rw [show a-↑(78+d:Nat)+↑(time d)=Flare.center a (time d)+↑(pos d) by
    unfold Flare.center;omega]
  exact s

def cross (m : Nat) := 52*(m/78-1)+time (m%78)

theorem earlier (m : Nat) (l : 78≤m) : cross m+22≤m := by
  have g : time (m%78)≤m%78+56 := (ready ⟨m%78,by omega⟩).2.1
  unfold cross;omega

theorem low (m : Nat) (l : 78≤m) : Flare.bit ((47:Int)+40*↑(cross m)-↑m)=false := by
  have z := (ready ⟨m%78,by omega⟩).2.2.2.2.1
  dsimp only at z
  rw [←z,phaseAt]
  exact Flare.same (by unfold cross;omega)

theorem high (h : Flare.Cut.PulseAt x a false) (m : Nat) (l : 78≤m) :
    run x (cross m) (a-↑m+↑(cross m))=true := by
  let k := m/78-1
  have p := h.flight (2*k)
  rw [decide_eq_false (by omega : ¬(2*k)%2=1),Bool.false_xor,
    show 26*(2*k)=52*k by omega] at p
  have z := baseHigh p (m%78) (by omega)
  rw [←run_add] at z
  rw [show a-↑m+↑(cross m)=a-13*↑(2*k:Nat)-↑(78+m%78:Nat)+↑(time (m%78)) by
    unfold cross k;omega]
  exact z


def delay (m : Nat) := (sample (m%78)).lag
def distance (m : Nat) := (sample (m%78)).offset
def shift (m : Nat) := (sample (m%78)).shift

theorem response (m : Nat) (l : 156≤m) :
    let p := phaseAt (m%78)
    (47+40*↑(cross m)-(m:Int))%143=p%143 ∧ sends p (delay m) (distance m)=true ∧
    shift m≤4 ∧ 3*cross m+delay m=2*m+2*distance m+11*shift m ∧
    cross m+48≤m ∧ 52≤cross m := by
  intro p
  have g : time (m%78)≤m%78+56 := (ready ⟨m%78,by omega⟩).2.1
  obtain ⟨a,b,c⟩ := gains ⟨m%78,by omega⟩
  dsimp only at a b c
  refine ⟨by unfold p phaseAt cross;omega,a,b,?_⟩
  unfold delay distance shift cross
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Surge
