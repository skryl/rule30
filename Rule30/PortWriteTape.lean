import Rule30.PortWriteBlock

/-!
Concatenate arbitrary writes. The two coordinate changes are
independent. A visit advances time by the duration of the card
and moves the boundary left by the size of its new record.
-/

namespace Rule30.PortWrite
open Carrier

def ticks : List Card → Nat
  | [] => 0
  | c :: cs => c.duration + ticks cs

def extent : List Card → Nat
  | [] => 0
  | c :: cs => c.width + extent cs

def compile : List Card → Row → Row
  | [], z => z
  | c :: cs, z => c.setup (compile cs z)

def applyCards : List Card → Bits → Bits
  | [], v => v
  | c :: cs, v => applyCards cs (c.update v)

theorem run_move (x : Row) (t s k : Nat) (i : Int) :
    run (move x t s) k i = run x (t+k) (i-s) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc t,run,run,step,step,ih,ih,ih]
    congr 2 <;> omega

theorem move_add (x : Row) (t s u r : Nat) :
    move (move x t s) u r = move x (t+u) (s+r) := by
  funext i
  rw [move,run_move,move]
  congr 1
  omega

theorem move_zero (x : Row) : move x 0 0=x := by
  funext i
  simp [move,run]

variable {x z : Row} {cs : List Card}

theorem ready (h : Agree 0 x (compile cs z)) :
    Agree 0 (move x (ticks cs) (extent cs)) z ∧
    read (move x (ticks cs) (extent cs))=applyCards cs (read x) := by
  induction cs generalizing x with
  | nil =>
    rw [extent,ticks,move_zero]
    exact ⟨h,rfl⟩
  | cons c cs ih =>
    rw [compile] at h
    rw [ticks,extent,← move_add,applyCards,← Card.record h]
    exact ih (Card.rest h)

theorem join (a b : List Card) (z : Row) :
    compile (a++b) z = compile a (compile b z) := by
  induction a <;> simp_all [compile]

theorem split {a b : List Card} (h : Agree 0 x (compile (a++b) z)) :
    Agree 0 (move x (ticks a) (extent a)) (compile b z) ∧
    read (move x (ticks a) (extent a))=applyCards a (read x) := by
  rw [join] at h
  exact ready h

theorem visit {a b : List Card} {c : Card} (h : Agree 0 x (compile (a++c::b) z)) :
    let t := ticks a + c.wait
    let p := -(extent a : Int)
    let v := applyCards a (read x)
    run x t (p-1)=c.gate.1 ∧ run x t p=c.gate.2 ∧
    run x t (p+1)=c.sample v 0 ∧ run x (t+1) p=c.bit v := by
  obtain ⟨l,r⟩ := split h
  rw [compile] at l
  have f := Card.fire l
  simp only [run_move,r,Card.duration] at f
  dsimp only
  rw [show -(extent a : Int)-1= -1-extent a by omega,
    show -(extent a : Int)+1=1-extent a by omega,
    Nat.add_assoc]
  simpa only [Int.zero_sub] using f

end Rule30.PortWrite
