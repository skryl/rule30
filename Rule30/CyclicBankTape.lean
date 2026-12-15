import Rule30.CyclicBankStream

/-! Install a finite bank between fixed periodic tails. An empty guard
record makes the first data arrival strictly later than the simultaneous
write. The receiver stays empty after the data pass. -/
namespace Rule30.CyclicBank
open Plan.Packed
set_option Elab.async false

def blank : Record := ⟨false,false⟩
def tape (w : List Record) : Bank := fun i => (blank::w)[i.toNat]?.getD blank
def seed (w : List Record) := row (tape w)

theorem tape.first (w : List Record) (i : Int) (l : i≤0) : tape w i=blank := by
  rw [tape,show i.toNat=0 by omega];rfl

theorem tape.record (w : List Record) (n : Nat) :
    tape w ↑(n+1)=w[n]?.getD blank := by simp [tape]

theorem tape.last (w : List Record) (i : Int) (l : ↑w.length<i) : tape w i=blank := by
  rw [tape,List.getElem?_eq_none (by rw [List.length_cons];omega)];rfl

/-- Both exteriors consist of repetitions of the same fixed 272 bits. -/
theorem tails (w : List Record) (j : Int) (l : j< -272*↑w.length ∨ 0≤j) :
    seed w j=raw blank (j%272).toNat := by
  rw [seed,row]
  rcases l with l|l
  · rw [tape.last w _ (by omega)]
  rw [tape.first w _ (by omega)]

theorem written (w : List Record) :
    storedWord (run (seed w) 9) 1 w.length=w.flatMap emit := by
  apply storedWord.read
  intro j l
  rw [show 1+j=j+1 by omega,tape.record,List.getElem?_eq_getElem l]
  rfl

theorem word (w : List Record) :
    stream receive (seed w) 0 (272*(w.length+1))=w.flatMap emit := by
  have p := reread (tape w) 0 (w.length+1)
  rw [Nat.mul_zero,storedWord] at p
  have t := (stored (tape w) 0 0).word
  simp only [Nat.mul_zero,Nat.zero_add,Int.natCast_zero,Int.mul_zero,Int.add_zero,
    tape.first _ 0 (by decide)] at t
  rw [seed,p,Int.natCast_zero,Int.mul_zero,t]
  exact written w

theorem silent (w : List Record) (t : Nat) (l : 272*(w.length+1)≤t) :
    receive (run (seed w) t)=[] := by
  rw [seed,receive.exact,tape.last w _ (by omega)]
  split <;> rfl

theorem complete (w : List Record) (n : Nat) :
    stream receive (seed w) 0 (272*(w.length+1)+n)=w.flatMap emit := by
  have t : stream receive (seed w) (0+272*(w.length+1)) n=[] := by
    apply stream.silent;intro j l;exact silent w _ (by omega)
  rw [stream.join,word,t,List.append_nil]

end Rule30.CyclicBank
