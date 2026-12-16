import Rule30.TrackGatherPanel

/-! A fixed in-command strobe for both alternatives on one panel.
One offset bit corrects for the moving clock polarity. -/
namespace Rule30.TrackGather
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal hiding start
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track hiding address
open TrackBeacon (Word tip queue)
set_option Elab.async false
set_option maxRecDepth 5500
open TrackSync (Good payload table size index address pin start duration)

open TrackReturn (Batch floorTime jump depth)
open TrackSync (origin period message words)

theorem residue (j : Nat) (a : Bool) (w : Word) :
    Queue.launch j (a::w)=(2^j+(if a then 2^(j+1) else 0))+
      2^(j+1+1)*(1+2*Queue.body w) := by
  rw [Queue.formula,Queue.body,Nat.pow_succ 2 (j+1),Nat.pow_succ 2 j,
    Nat.mul_assoc (2^j*2),Nat.mul_assoc (2^j)]
  cases a <;> simp [Bool.toNat,Nat.mul_add,←Nat.mul_assoc] <;> omega

def polarity (q : Clock) (j : Nat) := q.row (2^j+1) (q.tap (j+1))
def lag (q : Clock) (j : Nat) := 1+(if polarity q j then 0 else 2^(j+1))

theorem early (q : Clock) (j : Nat) (a : Bool) (w : Word) :
    q.row (Queue.launch j (a::w)+lag q j) (q.tap (j+1))=(!a) := by
  rw [residue,Nat.add_right_comm _ (2^(j+1+1)*_) _,q.periodic _ _ _ _ (q.decrease _)]
  have f := q.stride (2^j+1) (j+1) 1
  have g := q.stride (2^j+1) (j+1) 2
  rw [Nat.mul_one] at f
  rw [lag]
  cases a <;> cases v : polarity q j
  all_goals
    change q.row (2^j+1) (q.tap (j+1))=_ at v
    simp only [Bool.false_eq_true,↓reduceIte,Nat.add_zero]
  · rw [←Nat.add_assoc,f,v];decide
  · exact v
  · rw [show 2^j+2^(j+1)+(1+2^(j+1))=2^j+1+2^(j+1)*2 by omega,g,v];decide
  rw [Nat.add_right_comm,f,v];decide

variable {h : Nat} (v : Batch h) (b : Bool)

def event :=
  Unison.elapsed table (Weave.input (v.word b)) (index h)+lag (panel v) (address h)

theorem observed :
    (board v b).row (event v b) ((board v b).tap (pin h))=b := by
  rw [board,Queue.Flare.Focus.aged,Queue.Flare.Focus.location,event,←Nat.add_assoc,
    TrackReturn.Batch.epoch,start,Unison.absolute]
  obtain ⟨u,e⟩ := List.head?_eq_some_iff.mp (v.allowed b).reached
  change (panel v).row (Queue.launch (address h) (queue payload _ (index h))+_)
    ((panel v).tap (pin h))=_
  change queue payload (v.word b) (index h)=_ at e
  rw [e,pin,early,Bool.not_not]

end Rule30.TrackGather
