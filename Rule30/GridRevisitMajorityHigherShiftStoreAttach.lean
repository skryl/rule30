import Rule30.GridRevisitMajorityHigherShiftStoreSplit

/-!
Attach the common synchronizer after any preceding serial program.
A harmless identity instruction, the scanner padding, and the slide
select the required release phase. All three are input independent.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Fan
open Arithmetic (Tape)
open LampStop.Borrow.Script (Job code ticks value)
open Word (Route duration emits)
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
set_option Elab.async false

theorem concatenate (q p : List Job) (f : Diagonal.Tape) :
    supply (q++p) f=supply q (supply p f) := by
  funext i
  simp only [supply,LampStop.Borrow.Script.code_append,List.length_append]
  by_cases l : i<(code q).length
  · rw [dif_pos (by omega),List.getElem_append_left l,dif_pos l]
  rw [dif_neg l]
  by_cases g : i<(code q).length+(code p).length
  · rw [dif_pos g,List.getElem_append_right (by omega),dif_pos (by omega)]
  rw [dif_neg g,dif_neg (by omega),Nat.sub_add_eq]

def entered (t r : Nat) (w : List Bool) (q : List Job) := t+duration r w+ticks q

theorem length (k : Function) (t r : Nat) (w : List Bool) (q : List Job) :
    release t r w (q++script k)=entered t r w q+190 := by
  rw [release,entered,LampStop.Borrow.Script.ticks_append,size]
  omega

variable {x : Row} {t r m : Nat} {k : Function} {b : Bool} {v : Tape}
  {w : List Bool} {q : List Job}

theorem connect (h : Wired x t b r w (q++script k) 0 m v) :
    start x (entered t r w q) k (answer b w q) v (lag (entered t r w q+190) 0 m) := by
  have p := Route.endAt h
  rw [jobs,length,concatenate,←run_add] at p
  have a := runScript p
  rw [←run_add,origin,show Transit.Wake.site 0-1-↑t-↑(duration r w)-↑(ticks q)=
    origin (entered t r w q) 0 by unfold entered origin;omega] at a
  exact a

def prepare (t : Nat) (q : List Job) :=
  if (t+ticks q)%2=1 then q else q++[.op 2 false]

theorem odd (t : Nat) (q : List Job) : (t+ticks (prepare t q))%2=1 := by
  unfold prepare
  split
  · assumption
  rw [LampStop.Borrow.Script.ticks_append,show ticks [.op 2 false]=7 by rfl]
  omega

theorem same (t : Nat) (b : Bool) (w : List Bool) (q : List Job) :
    answer b w (prepare t q)=answer b w q := by
  unfold prepare
  split
  · rfl
  rw [answer,answer,LampStop.Borrow.Script.value_append]
  cases value (emits w b) q <;> rfl

def radius (t r : Nat) (w : List Bool) (q : List Job) :=
  2*r+((entered t 0 w (prepare t q)+190)/2)%2
def expiry (t r : Nat) (w : List Bool) (q : List Job) :=
  entered t (radius t r w q) w (prepare t q)+190

theorem divisible (t r : Nat) (w : List Bool) (q : List Job) : 4∣expiry t r w q := by
  have h := odd t q
  unfold expiry radius entered Word.duration Word.beginAt Word.span Word.age
  omega

def placement (t r : Nat) (w : List Bool) (q : List Job) (d : Nat) :=
  waitAt (expiry t r w q) d
def scale (t r : Nat) (w : List Bool) (q : List Job) (d : Nat) :=
  slide (expiry t r w q) 0 (placement t r w q d)
def image (F : Device) (t r : Nat) (w : List Bool) (q : List Job) (d : Nat)
    (k : Function) (v : Tape) :=
  board F t (radius t r w q) w (prepare t q++script k) 0 (placement t r w q d) v

variable {F : Device}

theorem split (h : Offers F t b) (r : Nat) (w : List Bool) (q : List Job)
    (d : Nat) (k : Function) (v : Tape) :
    Pair (image F t r w q d k v) (scale t r w q d) (low k (answer b w q)) (other k (answer b w q)) := by
  have p := connect (k:=k) (q:=prepare t q)
    (h.wired (radius t r w q) w _ 0 (placement t r w q d) v)
  rw [same] at p
  rw [image,board,length]
  exact pair p (padding (divisible t r w q) d)

theorem carry (h : Offers F t b) (r : Nat) (w : List Bool) (q : List Job)
    (d : Nat) (k : Function) (v : Tape) (l : 28678≤d) :
    Triple (image F t r w q d k v) (scale t r w q d) (low k (answer b w q)) (other k (answer b w q)) := by
  have p := connect (k:=k) (q:=prepare t q)
    (h.wired (radius t r w q) w _ 0 (placement t r w q d) v)
  rw [same] at p
  rw [image,board,length]
  exact triple p (padding (divisible t r w q) d) (enough (by unfold placement waitAt;omega))

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Fan
