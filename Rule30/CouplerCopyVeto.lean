import Rule30.CouplerCopyRead

/-! An actual one-cell distinction across *whole rows* at the rendezvous.
The counterfactual interchanges all later outcomes with one change.
Neither original execution contains an intervention. -/
namespace Rule30.Coupler.Copy
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move)
open Queue.Flare.Focus.Path (state live plus successor)
open Ruler (frame)
open Queue.Tower.Sentry.Canal
open Pulse (Word)
open Copper
open Flag (mark carries front scan scanned)
open CTS (halted)
set_option maxRecDepth 4096

open GuardFork
open Repetition (Failed Broken)

section
variable (q : Socket)

theorem coincide {u v : Word} {m : Nat}
    (e : age 0 v=age 0 u+2^(q.command+1)*m) (i : Int) (h : i≠q.origin) :
    run (q.start v) q.tick i=run (q.start u) q.tick i := by
  let j := q.station+i-↑q.tick
  have f (w : Word) : run (q.start w) q.tick i=frame (q.seed w) q.tick j := by
    rw [Socket.start,Copper.translate,Ruler.frame,
      show j+↑q.tick=q.station+i by unfold j;omega]
  rw [f,f]
  by_cases s : j<q.ray
  · unfold Socket.seed Copper.plug
    rw [Copper.lower _ _ _ _ _ s,Copper.lower _ _ _ _ _ s]
  have a : q.ray<j := by
    have hp := q.place
    have hs := q.position
    unfold j at *
    omega
  apply Ruler.same (a:=j) _ _ _ (Int.le_refl j)
  intro k l
  rw [q.above _ _ (by omega),q.above _ _ (by omega),Socket.original,Socket.entry,e,
    ←Nat.add_assoc]
  exact q.clock.periodic _ _ _ _ (Int.lt_of_lt_of_le a l)

theorem waiting (v : Word) (t : Nat) (h : t≤q.tick) :
    Lower (run (q.seed v) t) (q.port-41*↑(q.tick-t:Nat)) 4 := by
  apply Copper.rewound
  rw [←run_add,Nat.add_sub_of_le h]
  exact (q.panel v).1

theorem shared (v w : Word) {t : Nat} (h : t≤q.tick) {i : Int} (a : i≤41) :
    run (q.start v) t i=run (q.start w) t i := by
  let r := q.port-41*↑(q.tick-t:Nat)
  let u := (r-(q.station+i)).toNat
  have e : q.station+i=r-↑u := by
    have := q.reserved
    unfold u r Socket.station
    omega
  rw [Socket.start,Socket.start,Copper.translate,Copper.translate,e]
  exact (waiting q v t h u).trans (waiting q w t h u).symm

end

variable (n : Nat) (b : Bool)

theorem contact : run (x n b) (tick n) (origin n)=b := by
  rw [mounted]
  exact (socket n).capture (arm n b)

theorem only (i : Int) (h : i≠origin n) :
    run (x n true) (tick n) i=run (x n false) (tick n) i := by
  rw [mounted,mounted]
  refine coincide (socket n) (m:=3) ?_ _ h
  rw [ageLong,ageShort,Nat.mul_comm 3]
  rfl

theorem oneCell (i : Int) :
    run (x n true) (tick n) i≠run (x n false) (tick n) i ↔ i=origin n := by
  by_cases h : i=origin n
  · simp [h,contact]
  exact iff_of_false (fun k => k (only n i h)) h

theorem retarget :
    Copper.flip (run (x n b) (tick n)) (origin n)=run (x n (!b)) (tick n) := by
  funext i
  by_cases h : i=origin n
  · rw [h,Copper.flip,if_pos rfl,contact,contact]
  rw [Copper.flip,if_neg h]
  cases b
  · exact (only n i h).symm
  exact only n i h

def trial (t : Nat) : Row :=
  if t<tick n then run (x n b) t else
    run (Copper.flip (run (x n b) (tick n)) (origin n)) (t-tick n)

theorem preserved {t : Nat} (h : t<tick n) : trial n b t=run (x n b) t :=
  if_pos h

theorem replace {t : Nat} (h : tick n≤t) : trial n b t=run (x n (!b)) t := by
  rw [trial,if_neg (by omega),retarget,←run_add,Nat.add_sub_of_le h]

theorem sameColumn (t : Nat) {i : Int} (a : i≤41) :
    trial n b t i=run (x n (!b)) t i := by
  by_cases h : t<tick n
  · rw [preserved n b h,mounted,mounted]
    exact shared (socket n) _ _ (Nat.le_of_lt h) a
  rw [replace n b (by omega)]

theorem erase (k : Nat) (w : Word) :
    let q := socket n
    let v := input n b
    ¬ parse (q.sender v) q.width
      (fun i => trial n b (tick n) (i-q.station+↑(tick n))) k (b::w)=true := by
  let q := socket n
  let v := input n b
  have h : (fun i => trial n b (tick n) (i-q.station+↑(tick n)))=
      (fun i => q.edit v (i+↑q.tick)) := by
    funext i
    rw [trial,if_neg (Nat.lt_irrefl _),Nat.sub_self,run,mounted]
    change Copper.flip (run (q.start v) q.tick) q.origin (i-q.station+↑q.tick)=_
    rw [Socket.edit,Copper.flip,Copper.flip,Socket.start,Copper.translate]
    have := q.place
    rw [show q.station+(i-q.station+↑q.tick)=i+↑q.tick by omega]
    by_cases a : i+↑q.tick=q.port+31
    · rw [if_pos a,if_pos (by omega)]
    rw [if_neg a,if_neg (by omega)]
  dsimp only
  rw [h]
  exact q.erased (arm n b) _ _

end Rule30.Coupler.Copy
