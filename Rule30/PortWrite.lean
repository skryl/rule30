import Rule30.Commands

/-!
Compile a prescribed number of ticks at a stationary site. The site
is one before the last tick, so the program is independent of all
data to the right. On that last tick it can act on the arriving bit.
Every lower site of the next row can be prescribed independently.
-/

namespace Rule30.PortWrite
open Carrier
open Commands (Op act pair undo prepared advance_undo)

abbrev Bits := Nat → Bool

def past (q : Op) (z : Row) : Row :=
  undo q (fun i => z (i-1))

def lock (z : Row) : Op := (!z 0,true)

def prepare (z : Row) : Nat → Row
  | 0 => z
  | k+1 => past (lock (prepare z k)) (prepare z k)

def shield (v : Bits) : Bits
  | 0 => localRule true (v 0) (v 1)
  | j+1 => localRule (v j) (v (j+1)) (v (j+2))

def advanceBy (v : Bits) : Nat → Bits
  | 0 => v
  | n+1 => advanceBy (shield v) n

def read (x : Row) : Bits := fun i => x (i+1)

def suffix (v : Bits) (n : Nat) : Bits := fun j => v (n+j)

def after (b : Bool) (v : Bits) : Bits
  | 0 => localRule b (v 0) (v 1)
  | j+1 => localRule (v j) (v (j+1)) (v (j+2))

variable {x z : Row} {q : Op}

theorem base (h : Agree 0 x (past q z)) : x (-1)=q.1 ∧ x 0=q.2 := by
  have e := prepared q (fun i => z (i-1)) 0
  change ((past q z) (-1),past q z 0)=q at e
  exact ⟨(h _ (by decide)).trans (congrArg Prod.fst e),
    (h _ (by decide)).trans (congrArg Prod.snd e)⟩


theorem below (h : Agree 0 x (past q z)) (i : Int) (hi : i<0) :
    step x i=z i := by
  have a := (h.after 1 (i+1) (by omega)).trans
    (advance_undo q (fun j => z (j-1)) (i+1) (by omega))
  simpa only [ray,run,Int.natCast_one,Int.add_sub_cancel] using a

theorem centre (h : Agree 0 x (past q z)) : step x 0=act q (read x 0) := by
  obtain ⟨l,r⟩ := base h
  rw [step,show (0:Int)-1= -1 by decide,l,r]
  rfl

theorem next_read (h : Agree 0 x (past q z)) : read (step x)=after q.2 (read x) := by
  funext i
  cases i with
  | zero =>
    change localRule (x 0) (x 1) (x 2)=localRule q.2 (x 1) (x 2)
    rw [(base h).2]
  | succ i =>
    simp only [read,step,after,Int.natCast_add,Int.natCast_one,Int.add_sub_cancel] <;> congr 2 <;> omega

theorem locked (h : Agree 0 x (past (lock z) z)) :
    Agree 0 (step x) z ∧ read (step x)=shield (read x) := by
  constructor
  · intro j hj
    by_cases e : j=0
    · rw [e,centre h]
      simp [act,lock,localRule]
    exact below h j (by omega)
  · rw [next_read h]
    funext i
    cases i <;> rfl

theorem stages (n : Nat) (h : Agree 0 x (prepare z n)) :
    Agree 0 (run x n) z ∧ read (run x n)=advanceBy (read x) n := by
  induction n generalizing x with
  | zero => exact ⟨h,rfl⟩
  | succ n ih =>
    obtain ⟨l,r⟩ := locked (show Agree 0 x (past (lock (prepare z n)) (prepare z n)) from h)
    rw [Nat.add_comm n,run_add,run,run, Nat.add_comm 1,advanceBy,←r]
    exact ih l

end Rule30.PortWrite
