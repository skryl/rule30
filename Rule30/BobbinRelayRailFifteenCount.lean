import Rule30.BobbinRelayRailFifteenSlow
import Rule30.BobbinRelayRailFifteenFast

/-!
One period-15 count, two records of identical width. Consuming one
pulse gives HOLD and INC, consuming two gives guarded DEC and HOLD.
No bound on the initial or final count enters these record checks.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 2000000

def train : Nat → Trace
  | 0 => marker
  | i+1 => pulse15 ++ train i

def Has (x : Tape) (n i : Nat) := At x n (train i)

def weight (b : Bool) := if b then 2 else 1

variable {x s : Tape} {n i j : Nat} {b : Bool}

theorem boot (s : Tape) : Has (Rec.concat (7 : Nat).testBit 5 s) 5 0 := by
  have a : walk (List.replicate 5 cold) (7 : Nat).testBit 5=marker := by decide +kernel
  exact (launch (x:=Rec.concat (7 : Nat).testBit 5 s) (n:=5)
    (fun _ l => if_pos l) 5).trans a

theorem Has.cons (h : Has x n (i+1)) :
    At x n pulse15 ∧ Has (passes x 15) n i :=
  At.take (a:=pulse15) (b:=train i) h

theorem Has.drop (h : Has x n i) (l : j≤i) : Has (passes x (15*j)) n (i-j) := by
  induction j generalizing x i with
  | zero => exact h
  | succ j ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [show 15*(j+1)=15+15*j by omega,passes_add,Nat.succ_sub_succ_eq_sub]
      exact ih h.cons.2 (by omega)

theorem again (v : Window x n 237 (record b)) (h : Has x n i) (l : j≤i) :
    Window (passes x (15*j)) n 237 (record b) := by
  induction j generalizing x i with
  | zero => exact v
  | succ j ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [show 15*(j+1)=15+15*j by omega,passes_add]
      exact ih (v.cycle h.cons.1 (table b).2) h.cons.2 (by omega)

theorem add (h : Has x n i) (v : Window x n 237 (record b)) :
    Has x (n+237) (i+weight b) := by
  induction i generalizing x with
  | zero =>
    cases b
    · exact tailSlow v h
    · exact tailFast v h
  | succ i ih =>
    obtain ⟨p,t⟩ := h.cons
    have e : At x (n+237) pulse15 := (v.sweep p).trans (table b).1
    rw [Nat.succ_add]
    exact e.extend (b:=train (i+weight b)) (ih t (v.cycle p (table b).2))

theorem applyOne (h : Has x n i) (v : Window x n 237 (record b)) :
    Has (passes x 15) (n+237) (i+b.toNat) := by
  have z := (add h v).drop (j:=1) (by unfold weight;split <;> omega)
  cases b <;> simpa [weight] using z

theorem applyTwo (h : Has x n i) (v : Window x n 237 (record b))
    (ok : 0<i+b.toNat) :
    Has (passes x 30) (n+237) (i+b.toNat-1) := by
  have z := (applyOne h v).drop (j:=1) (by omega)
  rw [←passes_add] at z
  exact z

theorem test (h : Has x (n+1) i) : passes x 1 n=(i != 0) := by
  have e : (state x (n+1)).bit=(i != 0) := by
    cases i with
    | zero =>
      change At x (n+1) (cold::[hot,warm,hot,hot]) at h
      have r := List.cons.inj (show state x (n+1) :: trace (scan x) (n+1) 4=_ from h)
      rw [r.1];rfl
    | succ i =>
      have r := h.cons.1
      have t := List.cons.inj (show state x (n+1) :: trace (scan x) (n+1) 14=_ from r)
      rw [t.1];rfl
  exact e

theorem read (h : Has x (n+1) i) (l : j≤i) :
    passes x (15*j+1) n=(i != j) := by
  rw [passes_add,test (h.drop l)]
  by_cases z : i=j
  · simp [z]
  · rw [bne_iff_ne.mpr (show i-j≠0 by omega), bne_iff_ne.mpr z]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen
