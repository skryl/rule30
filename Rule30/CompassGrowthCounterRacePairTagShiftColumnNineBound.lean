import Rule30.CompassGrowthCounterRacePairTagShiftColumnNineTrace

/-!
For the exact same fields no observer with access to the whole
column so far can report earlier than the fast register without
a false alarm on a longer queue. For either latency an eight-bit
sliding decoder confuses the second command with an idle tick.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Column

def priorTo (f g : Signal) (t : Nat) := ∀u≤t,f u=g u

def causal (p : Signal → Nat → Prop) :=
  ∀f g t,priorTo f g t → p f t → p g t

def eightBack (f : Signal) (t : Nat) : Fin 8 → Bool := fun i => f (t+i.val)
def sevenBack (f : Signal) (t : Nat) : Fin 7 → Bool := fun i => f (t+i.val)

variable {n k t i : Nat}

theorem late_cyclic (l : t≤Scan.Early.endAt n+11) : line (dry n) t=cyclic t := by
  by_cases e : t≤Scan.Early.endAt n+9
  · exact start_bit e
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show Scan.Early.endAt n≤t by omega)
  rw [final_bits (by omega),finalWord,if_neg (by omega),cyclic,cyclic]
  apply Queue.Flare.same;unfold Scan.Early.endAt;omega

theorem unmoved (l : t≤close n+7) : earlier (finite n) t=cyclic (92+t) := by
  rw [earlier,finite_row]
  exact late_cyclic (by unfold Scan.Early.endAt amount;unfold close block at l;omega)

theorem identical (n : Nat) :
    priorTo (earlier (finite n)) (earlier (finite (n+1))) (close n+7) := by
  intro u h
  rw [unmoved h,unmoved (by unfold close block at *;omega)]

theorem earliest (p : Signal → Nat → Prop) (a : causal p)
    (safe : ∀m u,p (earlier (finite m)) u → close m+5≤u)
    (b : p (earlier (finite n)) t) : close n+8≤t := by
  apply Nat.le_of_not_gt
  intro e
  have g := safe (n+1) t (a _ _ _ (fun j h => identical n j (by omega)) b)
  unfold close block at *
  omega

def confused (slow : Bool) := if slow then 9 else 4

theorem same_eight (n : Nat) (slow : Bool) :
    let f := earlier (finite n)
    let s := offset slow+1
    eightBack f (1+s)=eightBack f (confused slow+s) := by
  funext j
  dsimp only [eightBack]
  have b := j.isLt
  rw [unmoved (by unfold offset close block;split <;> omega),
    unmoved (by unfold confused offset close block;split <;> omega)]
  exact (by decide +kernel : ∀q : Bool,∀k : Fin 8,
    cyclic (92+(1+(offset q+1)+k.val))=cyclic (92+(confused q+(offset q+1)+k.val))) slow j

theorem idle_diff (n : Nat) (slow : Bool) :
    expected (finite n) 1≠expected (finite n) (confused slow) := by
  have a : (source (finite n) 1).tape.head?=some false :=
    finite_head (by unfold block;omega)
  rw [expected,expected,if_pos (by decide),show ordinal 1=1 by decide,a,
    if_neg (by cases slow <;> decide)]
  decide

theorem shortest (n : Nat) (slow : Bool) (p : (Fin 8 → Bool) → Token) :
    ¬∀t≤close n,p (eightBack (earlier (finite n)) (t+(offset slow+1)))=
      expected (finite n) t := by
  intro e
  have a := e 1 (by unfold close block;omega)
  have b := e (confused slow) (by unfold confused close block;split <;> omega)
  exact idle_diff n slow (a.symm.trans ((congrArg p (same_eight n slow)).trans b))

theorem last_seven (n : Nat) :
    sevenBack (earlier (finite n)) (close n+2)=sevenBack (earlier (finite n)) 8 := by
  funext j
  have b := j.isLt
  dsimp only [sevenBack]
  rw [unmoved (n:=n) (t:=8+j.val) (by unfold close block;omega),earlier,finite_row]
  change line (dry n) (92+(close n+2+j.val))=_
  rw [show 92+(close n+2+j.val)=Scan.Early.endAt n+(6+j.val) by
      unfold close block Scan.Early.endAt amount;omega,
    final_bits (by omega)]
  exact (by decide +kernel : ∀i : Fin 7,finalWord (6+i.val)=cyclic (92+(8+i.val))) j

theorem eight_needed (n : Nat) (p : (Fin 7 → Bool) → Prop)
    (safe : ∀t<close n+2,¬p (sevenBack (earlier (finite n)) t)) :
    ¬p (sevenBack (earlier (finite n)) (close n+2)) := by
  rw [last_seven]
  exact safe 8 (by unfold close block;omega)

end Column

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
