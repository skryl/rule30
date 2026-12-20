import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatGuardShift

/-!
Reclassify k whole neutral commands as part of the incoming
calculation. A nearby aligned cut keeps exactly the same physical
remaining row as an installation from the shorter nominal time.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
open Zero (Pending)
open Ruler (frame)
open LampStop.Borrow.Toggle
set_option maxHeartbeats 1400000
set_option maxRecDepth 4100

structure Cut (T s k : Nat) : Prop where
  aligned : 12∣s
  early : s≤T
  size : k≤length T
  rest : length (T-s+216*k)=length T-k

variable {x y z : Row} {j : Int} {t T s n k m : Nat} {b v : Bool}

theorem choose (d : 12∣t) (l : t+340≤T) :
    ∃s k,t≤s ∧ s≤t+340 ∧ Cut T s k := by
  let k := t/326+1
  let u := 12*(326*k/12)
  have p : t≤u ∧ u≤t+326 ∧ u≤326*k ∧ 326*k≤u+11 ∧ 12∣u := by unfold u k;omega
  by_cases a : T%110≤98
  · exact ⟨u,k,p.1,by omega,p.2.2.2.2,by omega,by unfold length k;omega,by unfold length;omega⟩
  exact ⟨u+12,k,by omega,by omega,by omega,by omega,by unfold length k;omega,by unfold length;omega⟩

theorem Cut.same (e : Cut T s k) (j : Int) :
    edge (west j k) (T-s+216*k)=edge j T ∧
    nominal (T-s+216*k)=nominal T-s ∧
    date (T-s+216*k)=date T-s ∧
    offset (west j k) (T-s+216*k)=offset j T-↑s := by
  have w : edge (west j k) (T-s+216*k)=edge j T := by
    unfold edge west
    rw [e.rest]
    have := e.size
    omega
  have n : nominal (T-s+216*k)=nominal T-s := by
    unfold nominal
    rw [e.rest]
    have := e.early
    have := e.size
    omega
  have l : s≤nominal T := by have := e.early;unfold nominal;omega
  exact ⟨w,n,by unfold date;omega,by unfold offset date;omega⟩

theorem Cut.agree (e : Cut T s k) (h : Pending x j (T+wait n v) true) (a : 12∣T)
    (r : Below z (frame (lane x y j T) s) j) :
    lane (line z j (length T)) y (west j k) (T-s+216*k)=z := by
  obtain ⟨w,d,_⟩ := e.same j
  have f := trimmed (continued h a) (by unfold nominal;omega) e.aligned
    (by have := e.early;unfold nominal;omega) y
  have u := (held h (by unfold wait;omega) (length T)).keep (s/12)
    (by have := e.early;omega)
  rw [show 12*(s/12)=s by have := e.aligned;omega] at u
  funext i
  change Port.mount (line (line z j (length T)) (west j k) (length (T-s+216*k)))
    y (edge (west j k) (T-s+216*k)) (nominal (T-s+216*k)) i=z i
  rw [w,d,e.rest,cutLine e.size]
  by_cases l : i<j
  · have q := r i l
    unfold lane at q
    rw [f] at q
    refine Eq.trans ?_ q.symm
    rw [Port.mount,Port.mount,Drive.board,Drive.board]
    unfold edge
    split
    · rfl
    rw [u _ l,line,line,if_pos l,if_pos l]
  rw [Port.mount,Drive.board,if_neg (by unfold edge west;omega),line,if_neg l]

theorem Cut.resume (e : Cut T s k) (h : Pending x j (T+wait n v) true) (a : 12∣T)
    (r : Below z (frame (lane x (receiver (edge j T) y) j T) s) j)
    (p : Pending z j (T-s+wait m b) true) :
    Contact.Landed (view z (offset j T-↑s)) y (decide (m=0) && !b) (date T-s) := by
  have l := e.aligned
  have g := (through p (by unfold wait;omega) e.size).2
  rw [show T-s+wait m b+216*k=T-s+216*k+wait m b by omega] at g
  have u := land g (by omega) y
  obtain ⟨q,_,d,w⟩ := e.same j
  let v := T-s+216*k
  change Contact.Landed (view (lane (line z j (length T)) (receiver (edge (west j k) v) y)
      (west j k) v) (offset (west j k) v)) y _ (date v) at u
  unfold v at u
  rw [q,w,d,e.agree h a r] at u
  exact u

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
