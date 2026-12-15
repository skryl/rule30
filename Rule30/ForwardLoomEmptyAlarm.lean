import Rule30.ForwardLoomEmptyControl

/-! Ordinary tape exhaustion for the same four-rule table, with
its own literal commands and the same stationary detector. -/
namespace Rule30.ForwardLoom.PairRead.Empty
open Rotor.Front.Pair.Compass.Queue.Flare

def done (w : Word) := Halts CTS.next CTS.halted (CTS.initial prog w)
def ops (w : Word) := Switch.build (commands w)
def encoding := Switch.code ops initial
def row (w : Word) := encoding.row w

theorem exact (w : Word) : Prefix.alarm.eventually (row w) ↔ done w := by
  rw [row,encoding,Switch.exact,ops,Switch.effect,done,source]

theorem timing (w : Word) :
    (done w → Rotor.Front.Pair.Compass.Queue.Flare.first (row w) (43472*w.length+43488)) ∧
    (¬done w → ¬rings (row w)) := by
  have h := Switch.report (commands w) (initial w)
  rw [count,show 21736*(2*w.length+2)+16=43472*w.length+43488 by omega] at h
  rw [row,encoding,Switch.encoded,done,source]
  exact h

theorem skip (z : Word) (m : Nat) (p : Phase) :
    stops p (copies zero m++z) ↔ stops (p+slot m) z := by
  induction m generalizing p with
  | zero => simp [copies,slot]
  | succ m ih =>
    have h : p+1+1+slot m=p+slot (m+1) := by
      apply Fin.ext
      simp only [slot,Fin.val_add]
      split <;> split <;> simp [show (2:Fin 4).val=2 by decide] <;> omega
    rw [←h,copies,List.append_assoc]
    simp only [zero,List.cons_append,List.nil_append,pop,Plan.Target.emit,Bool.false_eq_true,ite_false,
      List.append_nil]
    exact ih _

theorem history (w : Word) : done (tape w) ↔ weight w%2=1 := by
  change stops 0 (tape w) ↔ _
  rw [first,zeroPhase,tape,(earlier w tailBits).2]
  change stops 0 (copies zero (weight w)++one) ↔ _
  generalize weight w=n
  rw [skip,Fin.zero_add,slot]
  split
  · refine iff_of_false ?_ (by omega)
    rw [show one=pair true++[] from rfl,evenPair _ (Or.inl rfl)]
    exact live 0
  refine iff_of_true ?_ (by omega)
  rw [show one=pair true++[] from rfl,evenPair _ (Or.inr rfl)]
  exact blank _

theorem allOutcomes :
    (marked [false,false,true] ∧ done [false,false,true]) ∧
    (¬marked [] ∧ done []) ∧
    (¬marked [false,true,false,false] ∧ ¬done [false,true,false,false]) ∧
    (marked [false,true,true,false] ∧ ¬done [false,true,true,false]) := by
  simp only [PairRead.classification,done,source]
  decide +kernel

end Rule30.ForwardLoom.PairRead.Empty
