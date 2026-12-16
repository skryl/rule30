import Rule30.CompassGrowthCounterRacePairTagShiftScanEarlySim

/-!
A pair of raw head copies can admit one extra item during any
second command, even at the last pop. The edit has support {8,10}
and its entire next-row effect has support {8,11}. The shifted
state then lies in the closed nine-site invariant. A sole edit
of the copy at 10 suffices to veto an immediate alarm.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Scan
namespace Early
open Queue.Flare (bit)
open Center.Reverse (word)

def current (n i : Nat) := run (dry n) (slot i+1)
def resultRow (n i : Nat) := run (dry n) (issue i)
def admit (z : Row) := Growth.replace (Growth.replace z 8 false) 10 false
def raised (z : Row) := Growth.replace (Growth.replace z 8 true) 11 true

variable {n i s t : Nat} {z : Row}

theorem opening_row (n i : Nat) :
    run (board.row (finite n)) (elapsed (2*i+1))=current n i := by
  rw [prepared_dry,←run_add,time,date_odd];rfl

theorem local_copy (l : i<4*block n) (j : Int) (u : j≤11) :
    current n i j=bit (12+39*10+j) := by
  rw [current,dry,before _ _ (by unfold head slot amount;unfold block at l;omega),periodic]
  apply Queue.Flare.same
  unfold slot;omega

theorem next_row (n i : Nat) : step (current n i)=resultRow n i := rfl

theorem change_two (l : i<4*block n) :
    let z := current n i
    let u := admit z
    z 8=true ∧ z 10=true ∧ u 8=false ∧ u 10=false ∧
    (∀q,q≠8 → q≠10 → u q=z q) ∧ pulse u=2 ∧ ¬alarm.fires u := by
  dsimp only
  have p : word (admit (current n i)) 3 5=word (current n i) 3 5 := by
    apply Center.words_equal
    intro j h
    rw [admit,Growth.replace,if_neg (by omega),Growth.replace,if_neg (by omega)]
  have a : pulse (current n i)=2 := by
    rw [current,dry_pulse (by unfold slot;omega),rhythm,
      show (slot i+1)%11=10 by unfold slot;omega];decide
  refine ⟨(local_copy l 8 (by decide)).trans (by decide),
    (local_copy l 10 (by decide)).trans (by decide),rfl,rfl,?_,?_,?_⟩
  · intro q b c
    rw [admit,Growth.replace,if_neg c,Growth.replace,if_neg b]
  · rw [pulse,p];exact a
  intro f
  have e : current n i 6=false := f ⟨0,by decide⟩
  rw [local_copy l 6 (by decide)] at e
  contradiction

theorem propagate (l : i<4*block n) :
    step (admit (current n i))=raised (resultRow n i) := by
  rw [←next_row]
  funext q
  by_cases a : q<7 ∨ 11<q
  · rw [raised,Growth.replace,if_neg (by omega),Growth.replace,if_neg (by omega),
      step,step,admit]
    repeat' rw [Growth.replace,if_neg (by omega)]
  rcases show q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 by omega with rfl|rfl|rfl|rfl|rfl <;>
    rw [raised,step] <;>
    simp [admit,Growth.replace,step,localRule,
      show current n i 7=true from (local_copy l _ (by decide)).trans (by decide),
      show current n i 8=true from (local_copy l _ (by decide)).trans (by decide),
      show current n i 9=false from (local_copy l _ (by decide)).trans (by decide),
      show current n i 10=true from (local_copy l _ (by decide)).trans (by decide),
      show current n i 11=true from (local_copy l _ (by decide)).trans (by decide)]

theorem next_two (l : i<4*block n) :
    let z := resultRow n i
    let u := step (admit (current n i))
    z 8=false ∧ z 11=false ∧ u 8=true ∧ u 11=true ∧
    (∀q,q≠8 → q≠11 → u q=z q) := by
  dsimp only
  rw [propagate l]
  refine ⟨(issue_base l 8 (by decide)).trans (by decide),
    (issue_base l 11 (by decide)).trans (by decide),rfl,rfl,?_⟩
  intro q b c
  rw [raised,Growth.replace,if_neg c,Growth.replace,if_neg b]

theorem entry (l : i<4*block n) :
    Cancel.Held (step (admit (current n i))) 0 := by
  rw [propagate l]
  have e (q : Int) (h : q≤13) :
      raised (resultRow n i) q=raised ether q := by
    rw [raised,raised,Growth.replace,Growth.replace,Growth.replace,Growth.replace,
      resultRow,issue_base l _ h]
  constructor
  · intro q h
    rw [e q (by omega),raised,Growth.replace,if_neg (by omega),Growth.replace,
      if_neg (by omega),ether]
    apply Queue.Flare.same
    unfold Cancel.color;omega
  have a : word (raised (resultRow n i)) 6 8=180 := by
    rw [Center.words_equal (y:=raised ether) (b:=6) (fun _ h => e _ (by omega))]
    decide +kernel
  have m := (Center.Reverse.crop (raised (resultRow n i)) 6 8).trans a
  exact (by decide +kernel : ∀v : Fin 512,v.val%256=180 →
      (Cancel.limit 0).testBit v.val=true)
    ⟨word _ _ 9,Center.Reverse.short ..⟩ m

theorem persistent (l : i<4*block n) (t : Nat) :
    Cancel.Held (run (admit (current n i)) (1+t)) (t%11) := by
  induction t with
  | zero => exact entry l
  | succ t ih =>
    rw [←Nat.add_assoc,run,show (t+1)%11=(t%11+1)%11 by omega]
    exact Cancel.Held.tick ih (by omega)

theorem no_alarm (l : i<4*block n) (t : Nat) :
    ¬alarm.fires (run (admit (current n i)) t) := by
  cases t with
  | zero => exact (change_two l).2.2.2.2.2.2
  | succ t =>
    rw [Nat.add_comm]
    exact dark (persistent l _) (by omega)

theorem veto (l : i<4*block n) :
    let u := Growth.replace (current n i) 10 false
    u 10=false ∧ (∀q,q≠10 → u q=current n i q) ∧
    step u 11=true ∧ ¬alarm.fires (step u) := by
  have e : step (Growth.replace (current n i) 10 false) 11=true :=
    ((dry_wire l).input true).2.2
  refine ⟨rfl,fun _ h => if_neg h,e,?_⟩
  intro f
  exact Bool.false_ne_true ((show step (Growth.replace (current n i) 10 false) 11=false
    from f ⟨5,by decide⟩).symm.trans e)

end Early

end Scan

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
