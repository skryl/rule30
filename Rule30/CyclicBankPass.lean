import Rule30.CyclicBankBranch
import Rule30.CyclicBankTape
import Rule30.CyclicBankLate

/-! Read both stationary record streams in chronological order. The
two streams are separate and interleaved in time. -/
namespace Rule30.CyclicBank
open Plan.Packed
set_option Elab.async false

def again (r : Record) := applyPair (emit r)

theorem stream.secondPeriod (s : Bank) (n : Nat) :
    stream second (row s) (272*n) 272=again (s n) := by
  have p : stream second (row s) (272*n) 43=[] := by
    apply stream.silent;intro j l
    rw [second.exact,if_neg (by omega)]
  have r : stream second (row s) (272*n+43+1) 228=[] := by
    apply stream.silent;intro j l
    rw [second.exact,if_neg (by omega)]
  exact (stream.join second (row s) (272*n) 43 (228+1)).trans (by
    rw [p,List.nil_append,stream,r,List.append_nil,second.exact,if_pos (by omega),
      show (272*n+43)/272=n by omega];rfl)

theorem stream.secondPass (s : Bank) (w : List Record) (n : Nat)
    (h : ∀ (j : Nat) (l : j<w.length), s ↑(n+j)=w[j]) :
    stream second (row s) (272*n) (272*w.length)=w.flatMap again := by
  induction w generalizing n with
  | nil => simp [stream]
  | cons r w ih =>
    have a : s ↑n=r := h 0 (by simp)
    rw [List.length_cons,show 272*(w.length+1)=272+272*w.length by omega,stream.join,
      stream.secondPeriod,a,show 272*n+272=272*(n+1) by omega,List.flatMap_cons,ih (n+1)]
    intro j l
    rw [show n+1+j=n+(j+1) by omega]
    exact h (j+1) (by simp [l])

theorem second.silent (w : List Record) (t : Nat) (l : 272*(w.length+1)≤t) :
    second (run (seed w) t)=[] := by
  rw [seed,second.exact,tape.last w _ (by omega)]
  split <;> rfl

theorem second.complete (w : List Record) (n : Nat) :
    stream second (seed w) 0 (272*(w.length+1)+n)=w.flatMap again := by
  have t : stream second (seed w) (0+272*(w.length+1)) n=[] := by
    apply stream.silent;intro j l;exact second.silent w _ (by omega)
  have v := stream.secondPass (tape w) (blank::w) 0 (by
    intro j l
    rw [Nat.zero_add,tape,show (j:Int).toNat=j by omega,List.getElem?_eq_getElem l];rfl)
  rw [Nat.mul_zero,List.length_cons,List.flatMap_cons] at v
  rw [stream.join,t,List.append_nil]
  exact v

end Rule30.CyclicBank
