import Rule30.PentaTollSwiftBootSoloDown
import Rule30.PentaTollSwiftBootSoloFIFO

/-! The first high after a delimiter is physically dropped.
All following highs and the delimiter itself are transmitted.
The raw zero-test contact detects an empty word of highs. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Down
open FIFO (segment)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1300000

def word (n : Nat) := List.replicate n true++[false]
def Starts (x : Row) (j n : Nat) := segment (seen x) j (n+1)=word n
def pulses (x : Row) (j : Nat) : Nat → List Bool
  | 0 => []
  | m+1 => send x j++pulses x (j+1) m

theorem cons (n : Nat) : word (n+1)=true::word n := by
  rw [word,word,List.replicate_succ,List.cons_append]

variable {x : Row} {j n : Nat}

theorem empty (x : Row) (j : Nat) : Starts x j 0 ↔ seen x j=false := by
  simp [Starts,segment,word]

theorem split (x : Row) (j n : Nat) :
    Starts x j (n+1) ↔ seen x j=true ∧ Starts x (j+1) n := by
  rw [Starts,cons,segment,List.cons.injEq]
  rfl

theorem Starts.reset (h : Starts x j n) : q x (j+(n+1))=false := by
  induction n generalizing j with
  | zero => rw [next];exact (empty _ _).mp h
  | succ n ih =>
    rw [show j+(n+1+1)=j+1+(n+1) by omega]
    exact ih ((split _ _ _).mp h).2

theorem Starts.report (v : Live x) (h : Starts x j n) (r : Nat) (l : r≤n) :
    zero x (j+r)=true ↔ n=0 ∧ q x j=false := by
  induction n generalizing j r with
  | zero =>
    rw [show r=0 by omega,Nat.add_zero,(v j).2.2,(empty _ _).mp h]
    simp
  | succ n ih =>
    obtain ⟨a,t⟩ := (split _ _ _).mp h
    cases r with
    | zero => rw [Nat.add_zero,(v j).2.2,a];simp
    | succ r =>
      rw [show j+(r+1)=j+1+r by omega,ih t r (by omega),next,a]
      simp

theorem Starts.sent (v : Live x) (h : Starts x j n) :
    pulses x j (n+1)=word (if q x j then n else n-1) := by
  induction n generalizing j with
  | zero =>
    rw [pulses,pulses,v.send_eq,(empty _ _).mp h]
    cases q x j <;> rfl
  | succ n ih =>
    obtain ⟨a,t⟩ := (split _ _ _).mp h
    rw [pulses,v.send_eq,a,ih t,next,a]
    cases q x j
    · rfl
    exact (cons n).symm

theorem Starts.decrement (v : Live x) (h : Starts x j n) (a : q x j=false) :
    pulses x j (n+1)=word (n-1) := by
  rw [h.sent v,a];rfl

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Down
