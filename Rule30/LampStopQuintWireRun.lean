import Rule30.LampStopQuintWireLogic

/-!
Every job emits its own binary instruction bit and returns a new
one-cell input for the next job. A diagnostic overwrite at any
generated instruction applies to the whole remaining computation.
-/
namespace Rule30.LampStop.Quint.Wire
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 2000000

def eval : List Job → Bool → Bool
  | [], b => b
  | a :: v, b => eval v (a.result b)

def deck (z : Row) (j : Int) : List Job → Row
  | [] => z
  | a :: v => install j a (deck z (j-208) v)

def field (z : Row) (j : Int) (v : List Job) (b : Bool) :=
  face j (branch b) (deck z j v)

def board := field (fun i => decide (i%2=0))

variable {x z : Row} {j : Int} {b : Bool} {a : Job} {u v w : List Job}

theorem append (u v : List Job) (b : Bool) : eval (u ++ v) b=eval v (eval u b) := by
  induction u generalizing b with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,eval,eval,ih]

theorem one (h : Fits x j (field z j (a :: v) b)) :
    run x 42 (j-30)=(b ^^ a.operand) ∧
    Fits (run x 522) (j-208) (field z (j-208) v (a.result b)) ∧
    ∀d,Fits (run (edited x j d) 480) (j-208) (field z (j-208) v (response a.table b d)) := by
  rw [field,deck] at h
  exact operate h

theorem run_prefix (h : Fits x j (field z j (u ++ v) b)) :
    Fits (run x (522*u.length)) (j-208*↑u.length)
      (field z (j-208*↑u.length) v (eval u b)) := by
  induction u generalizing x j b with
  | nil => simpa [eval,run] using h
  | cons a u ih =>
    rw [List.cons_append] at h
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,run_add,eval,
      show j-208*↑(u.length+1:Nat)=j-208-208*↑u.length by omega]
    exact ih (one h).2.1

theorem final (h : Fits x j (field z j v b)) :
    Fits (run x (522*v.length)) (j-208*↑v.length)
      (face (j-208*↑v.length) (branch (eval v b)) z) := by
  have h' : Fits x j (field z j (v ++ []) b) := by rw [List.append_nil];exact h
  exact run_prefix h'

theorem command (h : Fits x j (field z j (u ++ a :: v) b)) :
    run x (522*u.length) (j-208*↑u.length-4)=eval u b ∧
    run x (522*u.length+42) (j-208*↑u.length-30)=(eval u b ^^ a.operand) := by
  have q := run_prefix h
  rw [run_add]
  exact ⟨input q,(one q).1⟩

def forced (x : Row) (j : Int) (n : Nat) (d : Bool) :=
  put (run x (522*n+42)) (j-208*↑n-30) d

theorem redirect (h : Fits x j (field z j (u ++ a :: v) b)) (d : Bool) :
    Fits (run (forced x j u.length d) 480) (j-208*↑u.length-208)
      (field z (j-208*↑u.length-208) v (response a.table (eval u b) d)) := by
  rw [forced,run_add]
  exact (one (run_prefix h)).2.2 d

theorem mark (j : Int) (v : List Job) (b : Bool) :
    run (board j v b) (522*v.length) (j-208*↑v.length-4)=eval v b :=
  input (final (j:=j) (v:=v) (b:=b) (z:=fun i => decide (i%2=0))
    (x:=board j v b) (fun _ _ => rfl))

/-- When a job's table depends on the second argument, changing
only its generated command necessarily changes the command of
the immediately following job. -/
theorem affects_next {a' : Job} (h : Fits x j (field z j (u ++ a :: a' :: v) b)) :
    run (forced x j u.length (!(eval u b ^^ a.operand))) (480+42) (j-208*↑u.length-238) ≠
    run x (522*u.length+522+42) (j-208*↑u.length-238) ↔
    a.table (eval u b) false ≠ a.table (eval u b) true := by
  have q := one (run_prefix h)
  have r := redirect h (!(eval u b ^^ a.operand))
  rw [←show j-208*↑u.length-208-30=j-208*↑u.length-238 by omega,
    run_add,(one r).1,run_add,run_add x (522*u.length) 522,(one q.2.1).1,response,Job.result]
  cases eval u b <;> cases a.operand <;> cases a'.operand <;>
    simp [ne_comm]

end Rule30.LampStop.Quint.Wire
