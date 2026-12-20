import Rule30.TrackSpoolQuotientLinkCode
import Rule30.TrackSpoolQuotientAlarm

/-!
The two masks on one ordinary orbit. Every first marker has a second
socket exactly 7104 ticks later and 2448 sites west. Both are single
physical cells. The two observations share the same input command.
-/
namespace Rule30.TrackSpool.Quotient.Link
open LampStop
open LampStop.Octave (Edge Op execute flow tape tape_append transform)

def delay (f : Bool) := if f then 433407 else 426303
def gap (f : Bool) : Int := if f then 149332 else 146884

def read (f : Bool) (x : Row) (j : Int) : Nat → Tape
  | 0 => []
  | n+1 => run x (delay f) (j-gap f) :: read f (run x 866688) (j-298656) n

theorem sites (f : Bool) (x : Row) (j : Int) (n i : Nat) (r : i<n) :
    (read f x j n)[i]?=some (run x (866688*i+delay f) (j-298656*↑i-gap f)) := by
  induction n generalizing x j i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [read]
    | succ i =>
      rw [read,List.getElem?_cons_succ,ih _ _ _ (by omega),←run_add,
        show 866688+(866688*i+delay f)=866688*(i+1)+delay f by omega,
        show j-298656-298656*↑i-gap f=j-298656*↑(i+1:Nat)-gap f by omega]

variable {x y : Row} {j : Int} {q : R} {i : S} {k : Key} {c : Cell} {v : List Cell}

theorem from_probe (h : Edge x j .a i)
    (u : ∀r,r<j → x r=tape j (recover k) y r) :
    run x 63 (j-4)=decide (i=0) ∧
    run x 7167 (j-2452)=(decide (i=0) && k.keep) := by
  change ∀r,r<j → x r=tape j
    ([test true,test true] ++ [test k.keep,test k.keep] ++ Octave.compile (restore k)) y r at u
  simp only [List.append_assoc,tape_append] at u
  obtain ⟨a,d⟩ := flow h u
  rw [twice,show j-1224*↑[test true,test true].length=j-2448 by simp] at a
  rw [show j-1224*↑[test true,test true].length=j-2448 by simp] at d
  simp only [tape] at u d
  have g := Tap.shows h u
  have z := Tap.shows a d
  rw [←run_add,show j-2448-4=j-2452 by omega,Bool.and_comm] at z
  exact ⟨by simpa using g,z⟩

theorem displayed (f : Bool) (h : Edge x j .a (pack q))
    (u : ∀r,r<j → x r=tape j (place c) y r) :
    run x (delay f) (j-gap f)=if f then c.out q else c.hit q := by
  simp only [place,tape_append,Octave.size] at u
  obtain ⟨a,d⟩ := transform _ h u
  have g := from_probe a d
  rw [←run_add,←run_add,show j-146880-4=j-146884 by omega,
     show j-146880-2452=j-149332 by omega,show_hit] at g
  cases f
  · exact g.1
  exact g.2

theorem all (f : Bool) (h : Edge x j .a (pack q))
    (u : ∀r,r<j → x r=tape j (body v) y r) :
    read f x j v.length=axis f q v := by
  induction v generalizing x j q with
  | nil => rfl
  | cons c v ih =>
    rw [List.length_cons,read,axis]
    simp only [body,List.flatMap_cons,tape_append] at u
    rw [displayed f h u]
    obtain ⟨a,d⟩ := flow h u
    rw [place_step,place_size,show j-1224*↑(244:Nat)=j-298656 by omega] at a
    rw [place_size,show j-1224*↑(244:Nat)=j-298656 by omega] at d
    exact congrArg (List.cons _) (ih a d)

end Rule30.TrackSpool.Quotient.Link
