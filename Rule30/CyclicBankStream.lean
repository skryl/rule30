import Rule30.CyclicBankPort

/-! The full time stream from a fixed receiver equals the simultaneously
written spatial word. Absences are represented by unoccupied slots. -/
namespace Rule30.CyclicBank
open Plan.Packed
set_option Elab.async false

/-- Concatenate receiver outputs over *every* tick of [t,t+n). -/
def stream (f : Row → List Bool) (x : Row) (t : Nat) : Nat → List Bool
  | 0 => []
  | n+1 => f (run x t) ++ stream f x (t+1) n

theorem stream.join (f : Row → List Bool) (x : Row) (t a b : Nat) :
    stream f x t (a+b)=stream f x t a ++ stream f x (t+a) b := by
  induction a generalizing t with
  | zero => simp [stream]
  | succ a ih =>
    rw [Nat.succ_add,stream,stream,ih,List.append_assoc]
    rw [show t+1+a=t+(a+1) by omega]

theorem stream.silent (f : Row → List Bool) (x : Row) (t n : Nat)
    (e : ∀ j<n, f (run x (t+j))=[]) : stream f x t n=[] := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have a := e 0 (by omega)
    rw [Nat.add_zero] at a
    rw [stream,a,List.nil_append,ih]
    intro j l
    rw [show t+1+j=t+(j+1) by omega]
    exact e (j+1) (by omega)

theorem stream.period (s : Bank) (n : Nat) :
    stream receive (row s) (272*n) 272=receive (run (row s) (272*n+9)) := by
  have p : stream receive (row s) (272*n) 9=[] := by
    apply stream.silent;intro j l
    rw [receive.exact,if_neg (by omega)]
  have r : stream receive (row s) (272*n+9+1) 262=[] := by
    apply stream.silent;intro j l
    rw [receive.exact,if_neg (by omega)]
  exact (stream.join receive (row s) (272*n) 9 (262+1)).trans (by
    rw [p,List.nil_append,stream,r,List.append_nil])

/-- Read the slots, in order going west, on one simultaneous row. -/
def storedWord (x : Row) (n : Nat) : Nat → List Bool
  | 0 => []
  | m+1 => occupied x (244-272*(n:Int)) ++ storedWord x (n+1) m

theorem reread (s : Bank) (n m : Nat) :
    stream receive (row s) (272*n) (272*m)=storedWord (run (row s) 9) n m := by
  induction m generalizing n with
  | zero => simp [storedWord,stream]
  | succ m ih =>
    rw [show 272*(m+1)=272+272*m by omega,stream.join,stream.period,receive.port,
      show 272*n+272=272*(n+1) by omega,ih,storedWord]

theorem storedWord.read (s : Bank) (w : List Record) (n : Nat)
    (h : ∀ (j : Nat) (l : j<w.length), s ↑(n+j)=w[j]) :
    storedWord (run (row s) 9) n w.length=w.flatMap emit := by
  induction w generalizing n with
  | nil => rfl
  | cons r w ih =>
    have a : s ↑n=r := h 0 (by simp)
    have b := (stored s ↑n 0).word
    simp only [Nat.mul_zero,Nat.zero_add,Int.natCast_zero,Int.mul_zero,Int.add_zero,a] at b
    rw [List.length_cons,storedWord,b,List.flatMap_cons,ih (n+1)]
    intro j l
    rw [show n+1+j=n+(j+1) by omega]
    exact h (j+1) (by simp [l])

end Rule30.CyclicBank
