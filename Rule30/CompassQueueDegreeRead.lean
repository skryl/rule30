import Rule30.CompassQueueDegreeTime

/-!
Stationary 01 of full algebraic degree on physical inputs of every
width. The choice of address and capture time uses no input bits.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Degree
open Pulse (Word)
open Station
open Station.Choice (field split)
open Ruler (frame)
open Watched (alarm)
open Watched.Control.Motion.Vault (Ray.Report)

def output : Word := [false,true,true]
def grow : CTS.Program := ⟨1,by decide,fun _ => output⟩
def q := panel grow

theorem period : q.P=4096 := by
  change Tally.period (data grow).length*2^4=4096
  have e : width grow = 8 := by
    change max (Nat.log2 218) 0 + 1 = 8
    simp [Nat.log2]
  rw [length,e]
  rfl

def slot (m r : Nat) := 3*(m+3*r)
def k (m r : Nat) := slot m r+2
def beginAt (m r wait : Nat) := 2^(k m r)*112+wait
def scheduled (m r wait : Nat) := date q m (k m r) (beginAt m r wait)
def tick (t : Nat) := q.P*t
def site (t : Nat) := Station.start (tick t)+↑(tick t)

def code := host grow (fun w => (split (split w).2).2)
  (fun w => q.tap (k (split (split w).2).2.length (split w).1))
  (fun w => tick (split (split w).2).1)

def bits (r t : Nat) (w : Word) := field r (field t w)
def board (r t : Nat) (w : Word) := code.row (bits r t w)
def picked (r t : Nat) (w : Word) := run (board r t w) (tick t) (site t)

theorem placed (r t : Nat) (w : Word) :
    board r t w=splice grow w (q.tap (k w.length r)) (tick t) := by
  simp only [board,bits,code,Station.prepared,Choice.back]

theorem even (t : Nat) : tick t%2=0 := by rw [tick,period];omega

theorem raw (r t : Nat) (w : Word) :
    picked r t w=frame ((Queue.code grow).row w) (tick t) (q.tap (k w.length r)) := by
  rw [picked,placed]
  have e := Station.retained grow w _ (tick t) (tick t) _ (Int.le_refl (q.tap (k w.length r)))
  rw [Int.sub_add_cancel] at e
  exact e

theorem value (r t : Nat) (w : Word) :
    picked r t w=tap q (k w.length r) (t+launch 0 w) := by
  rw [raw,Queue.encoded,install,Panel.deck,tick]
  change frame (q.stream _) (q.P*_) _=_
  rw [q.offset,Nat.add_comm (launch 0 w)]
  rfl

theorem sensor (r t : Nat) (w : Word) :
    Ray.Report (board r t w) (due (tick t)) (picked r t w) := by
  rw [raw,placed]
  exact Station.signal _ _ _ _ (even _)

theorem observed (r t : Nat) (w : Word) :
    alarm.eventually (board r t w) ↔ picked r t w=true := by
  rw [picked,placed]
  exact Station.observed _ _ _ _ (even _)

theorem neutral (r t : Nat) (v w : Word) (i : Int) (a : i<site t) :
    run (board r t v) (tick t) i=run (board r t w) (tick t) i := by
  rw [placed,placed]
  exact Station.neutral _ _ _ _ a

theorem causal (r t : Nat) (w : Word) :
    let x := run (board r t w) (tick t)
    ∃ y : Row, (∀ i, y i=if i=site t then !(x i) else x i) ∧
      (alarm.eventually y ↔ ¬alarm.eventually x) := by
  rw [placed]
  let z := suffix grow w (q.tap (k w.length r))
  exact ⟨_,Station.change (tick t) z,Station.causal _ z (even t)⟩

theorem schedule (m r wait : Nat) :
    let t := scheduled m r wait
    beginAt m r wait≤t ∧ t≤beginAt m r wait+(2^(k m r)-order m) ∧
    full m (picked r t) := by
  obtain ⟨a,b,c⟩ := timing q (m:=m) (k:=k m r) (beginAt m r wait)
    (by unfold k slot;omega)
  refine ⟨a,b,?_⟩
  unfold full
  refine Eq.trans (cube_congr ?_) c
  intro w h
  rw [value,h]
  rfl

theorem depends (m r wait i : Nat) (a : i<m) :
    let t := scheduled m r wait
    ∃ l u : Word, l.length=i ∧ l.length+1+u.length=m ∧
      (alarm.eventually (board r t (l++false::u)) ↔
        ¬alarm.eventually (board r t (l++true::u))) := by
  obtain ⟨l,u,e,d,h⟩ := sensitive m i _ a (schedule m r wait).2.2
  refine ⟨l,u,e,d,?_⟩
  rw [observed,observed]
  exact (show ∀ x y : Bool, x≠y → (x=true ↔ ¬y=true) by decide) _ _ h

end Rule30.Rotor.Front.Pair.Compass.Queue.Degree
