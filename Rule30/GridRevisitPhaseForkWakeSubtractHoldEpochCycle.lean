import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochRead
import Rule30.GridRevisitPhaseForkWakeSubtractRoundWest

/-!
The current count chooses the initial control of an infinite arithmetic
program. Its first decision is at site 1 on every input. The corresponding
countdown and payload survive, travelling in the other direction.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Cycle
open LampStop.Borrow
open LampStop.Borrow.Triple
open LampStop.Borrow.Triple.Chain
open HiddenTile.Relay (put)
open Diagonal.Packets (readAt)
open Dense (mark pivot)
open TrackSpool.Quotient.Delay
set_option maxHeartbeats 3400000

def row (x : Row) (j : Int) (p t : Nat) (v : List Job) :=
  load x j p t (Round.plan v).stream (mark t)

variable {x : Row} {j : Int} {p t k : Nat} {c : Bool} {v : List Job}

theorem active (h : Fetch.Signal x j p (t+34*(8*k)) c) (v : List Job) :
    Round.Active (run (row x j p t v) (mark t)) 0 (decide (0<k)) v := by
  obtain ⟨a,b⟩ := Epoch.read h (Round.plan v).stream (mark t)
  intro n
  constructor
  · intro i l
    rw [Nat.zero_add,pack_get,row,
      show (0:Int)-1=↑(mark t)-1-↑(mark t) by omega,
      LampStop.Borrow.later,a]
  rw [row,show (0:Int)+1=↑(mark t)+1-↑(mark t) by omega,
    LampStop.Borrow.later,Nat.add_zero]
  exact b

theorem every (h : Fetch.Signal x j p (t+34*(8*k)) c) (l : 0<Chain.width v) (n : Nat) :
    Round.Active (run (row x j p t v) (mark t+Round.clock v n)) (Round.cursor 0 v n)
      (Round.control v (decide (0<k)) n) v := by
  rw [run_add]
  exact (active h v).laps l n

theorem paths (h : Fetch.Signal x j p (t+34*(8*k)) c) (l : 0<Chain.width v) :
    let y := row x j p t v
    (∀m,m≤k → run y (mark t+272*m) (1+272*↑m)=decide (m<k)) ∧
    run y (mark t+272*k+14) (15+272*↑k)=c ∧
    ∀n,run y (mark t+Round.clock v n) (Round.cursor 0 v n+1)=
      Round.control v (decide (0<k)) n := by
  refine ⟨?_,?_,fun n=>(every h l n).raw⟩
  · intro m b
    rw [show 1+272*↑m=site (mark t) t m+1 by unfold site;omega]
    exact (countdown h (Round.plan v).stream (mark t) b).2
  rw [show 15+272*↑k=site (mark t) t k+15 by unfold site;omega]
  exact (payload h (Round.plan v).stream (mark t)).2

theorem edit (h : Fetch.Signal x j p (t+34*(8*k)) c) (l : 0<Chain.width v) (b : Bool) :
    let y := run (row x j p t v) (mark t)
    let z := put y 1 b
    y 1=decide (0<k) ∧
    run z (272*k+14) (15+272*↑k)=(c ^^ decide (0<k) ^^ b) ∧
    ∀n,Round.Active (run z (Round.clock v n)) (Round.cursor 0 v n)
      (Round.control v b n) v := by
  have a := active h v
  refine ⟨a.raw,?_,fun n=>(a.write b).laps l n⟩
  rw [show 15+272*↑k=site (mark t) t k+15 by unfold site;omega]
  have q := Epoch.change h (Round.plan v).stream (mark t) b
  dsimp only at q
  rw [Int.sub_self,Int.zero_add] at q
  exact q

theorem periodic (j : Int) (t : Nat) (v : List Job) :
    Periodic (layer j t (Round.plan v).stream) := by
  obtain ⟨b,p,h,_,g⟩ := Round.periodic v
  obtain ⟨a,q,f,_,z⟩ := Round.spatial g h
  apply Periodic.rewind
  refine ⟨2*a,2*q,by omega,?_⟩
  intro i l
  rw [Time.west,Time.west,show pivot j-1-↑(i+2*q:Nat)=pivot j-1-↑i-2*↑q by omega,
    z.western _ _ (by omega)]

theorem fixed (j : Int) (t : Nat) (v : List Job) :
    ∃a q : Nat,0<q ∧ ∀(x y : Row) (p r : Nat) (i : Int),i< -↑(mark t)-↑a →
      row x j p t v (i-↑q)=row y j r t v i := by
  obtain ⟨a,q,f,z⟩ := periodic j t v
  refine ⟨a,q,f,?_⟩
  intro x y p r i l
  simp only [row,load,board,offset,if_pos (show i+ (pivot j+2*↑(mark t)-↑(mark t))<pivot j by omega),
    if_pos (show i-↑q+(pivot j+2*↑(mark t)-↑(mark t))<pivot j by omega)]
  rw [show (pivot j-1-(i-↑q+(pivot j+2*↑(mark t)-↑(mark t)))).toNat=
    (pivot j-1-(i+(pivot j+2*↑(mark t)-↑(mark t)))).toNat+q by omega,z _ (by omega)]

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Cycle
