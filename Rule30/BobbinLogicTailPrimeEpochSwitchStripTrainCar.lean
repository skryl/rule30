import Rule30.BobbinLogicTailPrimeEpochSwitchStripTrain
import Rule30.BobbinLogicTailPrimeEpochSwitchStripTrainCheck

/-! The carrier repeats with a spacing of four sites. Every pass
consumes three copies and adds twelve cells to the body. The next
carrier cells reappear exactly, for every following word. -/
namespace Rule30.WriteChain.Strip.Head.Train

private theorem rawDrop (w : Word) (u : Bool) (k : Nat) :
    (raw u w).drop (k+1)=(raw true (w.drop k)).drop 1 := by
  induction k generalizing u w with
  | zero => cases w <;> rfl
  | succ k ih =>
    cases w with
    | nil => rfl
    | cons a w => exact ih w a

theorem flank (v w : Word) (i j : Nat) (h : v.drop i=w.drop j) (n : Nat) :
    (forward v n).drop (i+n)=(forward w n).drop (j+n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [forward,forward,Nat.add_succ,Nat.add_succ,rawDrop,rawDrop _ _ (j+n),ih]

theorem east (v : Word) :
    (send (car++v)).drop 4=send v := by
  rw [update,update,List.drop_drop]
  exact flank _ _ 6 2 rfl 8

def inspect (v : Word) := (forward (pack (unit++v)) 8).drop 10

theorem radius (v : Word) (k n : Nat) (h : n+4≤k) :
    (inspect (v.take k)).take n=(send v).take n := by
  have a : (pack (unit++v.take k)).take (10+n+8)=(pack (unit++v)).take (10+n+8) := by
    rw [show 10+n+8=12+(n+4)+1+1 by omega]
    change false::false::(unit++v.take k).take (12+(n+4))=
      false::false::(unit++v).take (12+(n+4))
    rw [show 12=unit.length by rfl,List.take_append,List.take_append,List.take_take,Nat.min_eq_left h]
  rw [inspect,update,List.take_drop,List.take_drop,←forward_take,a,forward_take]

def Match (pre post : Word) :=
  allTails 4 (fun w => same (pack (unit++(pre++w))) 8 10 post)

theorem emit {pre post : Word} (h : post.length≤pre.length)
    (p : Match pre post=true) (v : Word) :
    (send (pre++v)).take post.length=post := by
  rw [←radius _ (pre.length+4) _ (by omega),List.take_append]
  apply certified _ (checked p v)
  simp only [pack,List.length_cons,List.length_append]
  omega

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem advance (v : Word) : send (car++v)=car++send v := by
  have p := emit (pre:=car) (post:=car) (Nat.le_refl _) (by decide +kernel) v
  have q := List.take_append_drop 4 (send (car++v))
  rw [show car.length=4 by rfl] at p
  rw [p,east] at q
  exact q.symm

theorem advanceUnit (v : Word) : send (unit++v)=unit++send v := by
  rw [unit,List.append_assoc,List.append_assoc,advance,advance,advance]
  simp only [List.append_assoc]

theorem traverse (v : Word) (n : Nat) : send (line n v)=line n (send v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [line,advanceUnit,ih,line]

end Rule30.WriteChain.Strip.Head.Train
