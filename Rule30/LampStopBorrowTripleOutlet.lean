import Rule30.LampStopBorrowTripleWeave
import Rule30.LampStopBorrowDrumThird
import Rule30.LampStopBorrowTripleTests

/-!
A full temporal continuation. No advance knowledge of any borrow or
of the script result is needed to fit the incoming stream. The east
has a fixed 18-cell header and an arbitrary continuation.
-/
namespace Rule30.LampStop.Borrow.Triple
open Diagonal (Digit send)
open Diagonal.Packets (readAt)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
open Diagonal (Tape)
open Drum (stage)
open Script (Job)

def join (a : List Digit) (u : Tape) : Tape := fun t =>
  if l : t<a.length then a[t] else u (t-a.length)
def lead (w : List Bool) := program w ++ Mode.third.suffix
def input (w : List Bool) (u : Tape) := join (lead w) (weave Mode.third.pad u)
def scene (j : Int) (x : Row) (g h r : Bool) (w : List Bool) (u : Tape) : Row :=
  fun i => if i<j then Drum.western j (input w u) i else fit j x [] (header g h r) i

@[simp] theorem lead_length (w : List Bool) : (lead w).length=10*w.length+10 := by
  rw [lead,List.length_append,program_length]
  rfl

theorem follows_join {u : Tape} {r n : Nat} (p : Follows u r n) (a : List Digit) :
    Follows (join a u) (r+6*a.length) (n+a.length) := by
  intro t l
  rw [join,dif_neg (by omega),p _ (by omega)]
  simp only [stage];congr 1;omega

theorem lead_code (w : List Bool) (v : List Digit) :
    Mode.third.code w v=lead w ++ route Mode.third.pad v := by
  rw [Mode.code,Mode.more,lead,List.append_assoc]

variable {x : Row} {j : Int} {g h r : Bool} {w : List Bool} {u : Tape}

theorem supply (j : Int) (x : Row) (g h r : Bool) (w : List Bool) (u : Tape) (t : Nat) :
    readAt (scene j x g h r w u) (j-1) t=input w u t := by
  have e (i : Int) (l : i+t<j) :
      run (scene j x g h r w u) t i=run (Drum.western j (input w u)) t i := by
    apply light_cone
    intro k _ b
    rw [scene,if_pos (by omega)]
  rw [←Drum.west_read j (input w u),readAt,readAt,e _ (by omega),e _ (by omega)]

theorem entry (j : Int) (x : Row) (g h r : Bool) (w : List Bool) (u : Tape) :
    trim (line (scene j x g h r w u) j 0 9)=key g h r := by
  have e := installed j x [] (header g h r)
  rw [size] at e
  rw [driven,same (y:=fit j x [] (header g h r)) _ (fun i l =>
    by rw [scene,if_neg (by omega)]),e,form]

theorem ready_prefix (j : Int) (x : Row) (g h r : Bool) (w : List Bool) (u : Tape) (n : Nat) :
    Reads (scene j x g h r w u) (j-1) 0 (Mode.third.code w (pack u n)) := by
  rw [lead_code,←weave_prefix]
  intro t l
  rw [Nat.zero_add,supply,input,join]
  split
  next p => rw [List.getElem_append_left p]
  next p => rw [List.getElem_append_right (by omega),pack_get]

theorem outlet (j : Int) (x : Row) (p : Valid g h r) (w : List Bool) (u : Tape) (t : Nat) :
    readAt (scene j x g h r w u) (j+16-1) (10*w.length+18+t)=u t := by
  have a := transfer (ready_prefix j x g h r w u (t+1)) p (entry j x g h r w u)
  have e := a.data t (by simp)
  have b : Mode.third.time 0 w=10*w.length+18 := by rw [Mode.time,Nat.zero_add];rfl
  rw [Mode.place,b,show Mode.third.distance=16 from rfl,Nat.zero_add,
      show j+16-↑(10*w.length+18:Nat)-1=j+16-1-↑(10*w.length+18:Nat) by omega,
      later,pack_get] at e
  exact e

theorem east (j : Int) (x : Row) (g h r : Bool) (w : List Bool) (u : Tape)
    (i : Int) (l : j+18≤i) : scene j x g h r w u i=x i := by
  rw [scene,if_neg (by omega)]
  apply limits
  rw [size];omega

theorem signal (j : Int) (x : Row) (p : Valid g h r) (w : List Bool)
    (v : List Job) (t : Nat) :
    Drum.alarm (scene j x g h r w (Drum.play v)) (j+16) t ↔
      10*w.length+18+Drum.epoch v≤t ∧ (t-(10*w.length+18))%3=0 ∧
      Script.value (Mode.third.value g h r w) v=true :=
  Drum.third (ready_prefix _ _ _ _ _ _ _ 0) p (entry _ _ _ _ _ _ _) (outlet _ _ p _ _) _

end Rule30.LampStop.Borrow.Triple
