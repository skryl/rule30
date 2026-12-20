import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochStation
import Rule30.GridRevisitPhaseForkWakeSubtractHoldDistancePins

/-!
The fixed-site arithmetic, the unconsumed moving count and the delayed
payload are simultaneous. A periodic instruction tail gives one common
western period at each nominal entry date, independent of the count.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Station
open LampStop.Borrow.Toggle
open LampStop.Borrow
open HiddenFollow.Pair (Bits)
open Ruler (frame)
open Dense (mark pivot)
set_option maxHeartbeats 1900000
set_option maxRecDepth 3500

variable {x : Row} {j : Int} {p t k : Nat} {c d b : Bool} {f : Program} {n q : Nat}

theorem trace (h : Fetch.Signal x j p (t+34*(8*k)) c) (d : Bool) (f : Program) :
    let y := row x j p t d f
    (∀m,m≤k → run y (mark t+272*m) (-3+272*↑m)=decide (m<k)) ∧
    run y (mark t+272*k+14) (11+272*↑k)=c ∧
    ∀n,run y (start t n) (-19)=Toggle.value f (bit k d) n := by
  have g : Status (Dense.mount x j p t) j t k c := (Dense.mounted h).2
  have z (u : Nat) :
      run (row x j p t d f) u (-3-↑(mark t)+↑u)=
        frame (Dense.mount x j p t) u (pivot j+1) := by
    change frame (Switch.mount x j p t d (target f)) u (-3-↑(mark t))=_
    rw [Switch.copied _ _ (by omega),
      show -3-↑(mark t)+Switch.shift j t=pivot j+1 by unfold Switch.shift;omega]
  refine ⟨?_,?_,fun n=>(raw h d f n).1⟩
  · intro m l
    have a := z (date t m)
    rw [show -3-↑(mark t)+↑(date t m)= -3+272*↑m by unfold date;omega] at a
    exact a.trans (g.tick l).2
  have a := z (date t k+14)
  rw [show -3-↑(mark t)+↑(date t k+14:Nat)=11+272*↑k by unfold date;omega] at a
  exact a.trans g.payload.2

theorem Linked.returns (h : Linked x f b) (w : ∀r,n≤r → f (r+q)=f r)
    (u : Nat) (l : 96*(n+1)≤u) (i : Int) (e : i≤ -48) :
    run x (u+96*q) i=run x u i := by
  let a := u/24
  let r := u%24
  have enough : 4*(n+1)≤a := by unfold a;omega
  have b0 : ∀k,n+1≤k → prepend f (k+q)=prepend f k := by
    intro k m
    cases k with
    | zero => omega
    | succ k => rw [show k+1+q=k+q+1 by omega,prepend,prepend,w _ (by omega)]
  have v := Toggle.cycle b0
  have z : stock (tape (prepend f)) (2+(a+4*q))=stock (tape (prepend f)) (2+a) := by
    apply sameStock
    intro m
    rw [show 2+(a+4*q)+m=2+a+m+4*q by omega,v _ (by omega)]
  have g : ∀j : Int,j≤ -24 →
      run x (24*(a+4*q)) j=run x (24*a) j := by
    intro j m
    rw [Resume.next h (a+4*q) j (by omega),Resume.next h a j (by omega),
      face,face,if_pos (by omega),if_pos (by omega),z]
  have b1 : u=24*a+r := by unfold a r;omega
  rw [show u+96*q=24*(a+4*q)+r by omega,b1,run_add,run_add x]
  exact Periodic.cone g r i (by unfold r;omega)

theorem periodic (h : Fetch.Signal x j p (t+34*(8*k)) c)
    (d : Bool) (l : 0<q) (w : ∀r,n≤r → f (r+q)=f r) :
    ∃a m : Nat,0<m ∧ a+m≤3^(mark t+17+96*(n+1)+96*q) ∧
      ∀i : Int,i≤ -49-↑a → row x j p t d f (i-↑m)=row x j p t d f i := by
  have z : ∀u : Nat,mark t+17+96*(n+1)≤u → ∀i : Int,i≤ -48 →
      run (row x j p t d f) (1*(u+96*q)) i=run (row x j p t d f) (1*u) i := by
    intro u m i e
    have r := (join h d f).returns w (u-(mark t+17)) (by omega) i e
    rw [←run_add,←run_add,show mark t+17+(u-(mark t+17)+96*q)=1*(u+96*q) by omega,
      show mark t+17+(u-(mark t+17))=1*u by omega] at r
    exact r
  simpa using Periodic.clocks (by decide : 0<1) (by omega : 0<96*q) z

def board (a b : Bits) (c : Bool) (n r : Nat) (d : Bool) (f : Program) :=
  row (Distance.Alarm.cropped a b c n r [] (fun _=>false))
    (Distance.point n) (Distance.phase n) (Distance.nominal n) d f

theorem blank (a b : Bits) (c : Bool) (m r : Nat) (d : Bool) (f : Program)
    (i : Int) (l : Distance.Alarm.wall m r≤i+Switch.shift (Distance.point m) (Distance.nominal m)) :
    board a b c m r d f i=false := by
  rw [board,row,Switch.east _ (by
    unfold Distance.Alarm.wall at l
    have z : Distance.point m≤0 := by unfold Distance.point Half.source;omega
    omega),Distance.Alarm.cropped,if_neg (by omega)]

theorem common (m : Nat) (d : Bool) (l : 0<q) (w : ∀r,n≤r → f (r+q)=f r) :
    ∃a p : Nat,0<p ∧ ∀(u v z g : Bits) (c b : Bool) (r s : Nat)
      (i : Int),i< -↑a → board u v c m r d f (i-↑p)=board z g b m s d f i := by
  let z : Bits := fun _=>false
  obtain ⟨a,p,r,_,e⟩ := periodic (Distance.Alarm.signal z z false m 0 [] (fun _=>false)) d l w
  refine ⟨49+a+mark (Distance.nominal m),p,r,?_⟩
  intro u v g j c b r s i l
  have h := e i (by omega)
  rw [row,Switch.west _ (by omega),Switch.west _ (by omega)] at h
  rw [board,board,row,row,Switch.west _ (by omega),Switch.west _ (by omega)]
  exact h

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Station
