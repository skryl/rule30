import Rule30.QueueDialLeadCompare
import Rule30.CompassQueueFlareMillSocketRead

/-! A fixed site reports agreement of arbitrary literal strings. One change to the comparison pin reverses the stationary result and controls the westbound packet. -/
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


variable {x : Row} {u : Pairs} {k : Nat}

private theorem extra {f : Nat → Bool} {n : Nat} (p : Pairs) (h : Hit f n) :
    Hit (splice Flare.Mill.Socket.clock f (cost p)) (cost p+n) := by
  rw [show cost p=11*(3*p.length) by unfold cost;omega]
  exact h.later (fun _ => rfl) _

private theorem idle {f : Nat → Bool} (p : Pairs) (h : Quiet f) :
    Quiet (splice Flare.Mill.Socket.clock f (cost p)) := by
  rw [show cost p=11*(3*p.length) by unfold cost;omega]
  exact h.later (fun _ => rfl) _

theorem decision (h : Armed x u k) (g : 4*u.length+1≤k) :
    let T := cost u+due k
    run x (cost u) (pin k)=QueueVeto.Compare.same u ∧
      (QueueVeto.Compare.same u=true →
        Hit (trace x 2) T ∧ Quiet (changed x u k) ∧
        Flare.Cut.PulseAt (run x (cost u+28)) (anchor k) false) ∧
      (QueueVeto.Compare.same u=false →
        Quiet (trace x 2) ∧ Hit (changed x u k) T ∧
        ∀t z,z<pin k-9 → run x (cost u+5+t) z=Flare.bit (38+z+39*↑(cost u+5+t:Nat))) := by
  intro T
  have a := result h
  have b := switch a
  refine ⟨a.2,?_,?_⟩
  · intro v
    rw [v] at a b
    rw [returns h g,edit h g,run_add]
    exact ⟨extra u (alarm a (by omega)),idle u (quiet b (by omega)),send a⟩
  intro v
  rw [v] at a b
  rw [returns h g,edit h g]
  refine ⟨idle u (quiet a (by omega)),extra u (alarm b (by omega)),?_⟩
  intro t z l
  rw [Nat.add_assoc,run_add,hold a _ _ l]
  exact Flare.same (by unfold cost pin;omega)

theorem equivalence (h : Armed x u k) (g : 4*u.length+1≤k) :
    (∃t,double (trace x 2) t) ↔ QueueVeto.Compare.same u=true := by
  obtain ⟨_,a,b⟩ := decision h g
  constructor
  · rintro ⟨t,s⟩
    cases r : QueueVeto.Compare.same u
    · exact False.elim ((b r).1.absent t s)
    rfl
  exact fun p => ⟨_,(a p).1.first.1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Lead
