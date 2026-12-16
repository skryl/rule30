import Rule30.CanalSpareClock

namespace Rule30.Copper.Spare
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Dial.Collision (Wire)
open Pulse (Word)
open Queue.Binary (age body)
open Queue.Flare.Focus.Path (live state)
open Queue.Tower.Sentry.Canal
open Repetition
open Ruler (frame)
open GuardFork (Socket)
open Dart (Ray)
set_option maxRecDepth 4096
set_option Elab.async false
variable (q : Socket) (v : Word)

/-! The moving parse uses this particular physical tap, not a
separate representation of the selected bit. -/
variable (n : Nat)
local notation "c" => clock q v n
theorem table : Queue.Binary.Loaded (c) q.prog := by
  rw [Queue.Binary.Loaded,Queue.Binary.table]
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i _ h
  rw [List.getElem_ofFn]
  change seed q v n (header q n+↑i)=_
  rw [literal q v n _ (by omega),show header q n+↑i-header q n=↑i by omega,
    Socket.base,if_neg (by omega),show ((↑i:Int)).toNat=i by omega]
  change ((Queue.Fast.raw q.prog)[i]?).getD false=_
  rw [List.getElem?_eq_getElem h];rfl

theorem advance (i : Nat) (l : live q.prog v (i+1)) :
    let t := Queue.Binary.elapsed q.prog v i
    let z := state q.prog v i
    Queue.Binary.State (c) z t ∧ Queue.Binary.parse (c) q.width ((c).row t) i z.tape=true ∧
      ∃ k,0<k ∧ (∀d,Queue.Binary.Move (c) (Queue.Fast.shape q.prog) ((c).row t) d ↔ d=k) ∧
        t+k=Queue.Binary.elapsed q.prog v (i+1) ∧ Queue.Binary.State (c) (CTS.next z) (t+k) :=
  Queue.Binary.move (table q v n) rfl l

theorem rank : (c).tap (q.command+1)=anchor q n := by
  have h := Ruler.front ((c).change (q.command+1)) q.tick
  change Rightmost (frame (frame (seed q v n) (q.period*2^(q.command+1))) q.tick) _ _ at h
  rw [←Ruler.add,Nat.add_comm,Ruler.add] at h
  apply h.unique
  have f := Atlas.shiftFlip (period q v) (-anchor q n)
  rw [show 0- -anchor q n=anchor q n by omega] at f
  apply GuardMeet.transfer f
  intro i k
  rw [atDate q v n _ (by omega),Copper.place,show -anchor q n+i=i-anchor q n by omega]

theorem tap {w : Word} (e : age 0 v+q.elapsed=age q.command w) :
    (c).row q.elapsed ((c).tap (q.command+1))=(!w.headD true) ∧
    (c).tap (q.command+1)+↑q.tick=site q n := by
  rw [rank]
  constructor
  · change frame (seed q v n) q.tick (anchor q n)=_
    rw [atDate q v n _ (by omega),Int.sub_self,(observed q v e).1]
  unfold anchor;omega

theorem right : ∀i>bound q n-↑q.tick,seed q v n i=false := by
  intro i l
  exact (Edge.restored (bounded q v n) q.tick).2 0 (Nat.zero_le _) i
    (by simpa only [Int.natCast_zero,Int.add_zero] using l)

end Rule30.Copper.Spare
