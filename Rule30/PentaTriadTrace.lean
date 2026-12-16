import Rule30.PentaTriadHalt

namespace Rule30.Penta.Triad
open Rule30.Penta.Counter
open Counter.Symbol
set_option Elab.async false
set_option maxRecDepth 4096
variable {Q : Type} {p : Program Q} {i j k : Q} {q t b z : Bool} {r : Bool}
variable {s : Two.Config Q}
open Token
variable {a : Token Q} {u v w y : Word Q}

def trace (p : Program Q) (q : Bool) (u : Word Q) : Nat → Bool
  | 0 => (read p q u).high
  | n+1 =>
    let e := read p q u
    trace p e.last e.out n

def output (p : Program Q) (s : Two.Config Q) := trace p false (beginAt s)

theorem success (h : Two.stopped p s) (n : Nat) : output p s n=true := by
  unfold output
  induction n with
  | zero => rw [trace,forever h]
  | succ n ih => rw [trace,forever h];exact ih

theorem quiet (h : Pass p q u t v) : trace p q u 0=false := by
  rw [trace,show read p q u=_ from h]

theorem move (h : Pass p q u t v) (n : Nat) : trace p q u (n+1)=trace p t v n := by
  unfold Pass at h
  rw [trace,h]

theorem exitTime (h : ¬Two.stopped p s) :
    ∃m,0<m ∧ m≤4 ∧
      (∀j,j<m → output p s j=false) ∧
      ∀n,output p s (n+m)=output p (Two.step p s) n := by
  unfold output
  rcases instruction h with a|⟨_,_,_,_,a,b,c,d⟩
  · exact ⟨1,by decide,by decide,fun j l => by rw [show j=0 by omega,quiet a],move a⟩
  refine ⟨4,by decide,by decide,?_,?_⟩
  · intro j l
    match j with
    | 0 => exact quiet a
    | 1 => rw [move a,quiet b]
    | 2 => rw [move a,move b,quiet c]
    | 3 => rw [move a,move b,move c,quiet d]
    | _+4 => omega
  intro n
  rw [move a,move b,move c,move d]


end Rule30.Penta.Triad
