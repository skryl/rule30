import Rule30.RingChoiceBroadcast

/-!
A single pin complements every later bit on its moving ray. A following
ray records the OR of its two neighbors as a change between adjacent
ticks. No assumptions on the rest of the row are needed.
-/
namespace Rule30.RingChoice.Line
open Cascade
set_option Elab.async false
set_option maxHeartbeats 2500000

def edit (x : Row) (i : Int) (b : Bool) : Row :=
  fun j => if j=i then x j ^^ b else x j

def Same (x y : Row) (i : Int) (b : Bool) :=
  (∀j, i<j → y j=x j) ∧ y i=(x i ^^ b)

variable {x y : Row} {i : Int} {b : Bool}

theorem changed (x : Row) (i : Int) (b : Bool) : Same x (edit x i b) i b :=
  ⟨fun j l => by rw [edit,if_neg (by omega)],by rw [edit,if_pos rfl]⟩

theorem Same.advance (p : Same x y i b) (t : Nat) :
    Same (run x t) (run y t) (i+↑t) b := by
  induction t with
  | zero => simpa [run] using p
  | succ t ih =>
    constructor
    · intro j h
      rw [run,run,step,step,ih.1 _ (by omega),ih.1 _ (by omega),ih.1 _ (by omega)]
    rw [run,run,step,step,show i+↑(t+1:Nat)-1=i+↑t by omega,
      ih.2,ih.1 _ (by omega),ih.1 _ (by omega)]
    unfold localRule
    exact Bool.xor_right_comm _ _ _

def turn (x : Row) (r t : Nat) := signal x (r+2) t ^^ signal x (r+2) (t+1)

theorem truth (x : Row) (r t : Nat) :
    turn x r t=(signal x r t || signal x (r+1) t) := by
  have h := update x 0 t (↑(r+2:Nat))
  rw [show ↑(r+2:Nat)-(1:Int)=↑(r+1:Nat) by omega,show ↑(r+2:Nat)-(2:Int)=↑r by omega] at h
  simp only [frame,Int.zero_add] at h
  rw [turn,signal,signal,h]
  simp [signal,Bool.or_comm]

theorem gate (r t : Nat) (p : Same x y (-↑(r+1:Nat)) b) :
    turn y r t=(signal x r t || (signal x (r+1) t ^^ b)) := by
  have h := p.advance t
  rw [truth,signal,signal,h.1 _ (by omega),show ↑t-↑(r+1:Nat)= -↑(r+1:Nat)+(t:Int) by omega,
    h.2,signal,signal]
  congr 3 <;> omega

def late (x : Row) (r s : Nat) (b : Bool) := edit (run x s) (↑s-↑(r+1:Nat)) b

theorem switch (x : Row) (r s u : Nat) (b : Bool) :
    ((run (late x r s b) u (↑(s+u:Nat)-↑(r+2:Nat))) ^^
      (run (late x r s b) (u+1) (↑(s+u+1:Nat)-↑(r+2:Nat)))) =
    (signal x r (s+u) || (signal x (r+1) (s+u) ^^ b)) := by
  have q := (changed (run x s) (↑s-↑(r+1:Nat)) b).advance u
  rw [←run_add,show (↑s-↑(r+1:Nat))+(u:Int)=↑(s+u:Nat)-↑(r+1:Nat) by omega] at q
  rw [late,show run _ (u+1)=step (run (edit (run x s) (↑s-↑(r+1:Nat)) b) u) from rfl,step,show ↑(s+u+1:Nat)-↑(r+2:Nat)-1=↑(s+u:Nat)-(↑(r+2:Nat):Int) by omega,
    show ↑(s+u+1:Nat)-↑(r+2:Nat)=↑(s+u:Nat)-(↑(r+1:Nat):Int) by omega,
    show ↑(s+u:Nat)-↑(r+1:Nat)+1=↑(s+u:Nat)-(↑r:Int) by omega,
    q.2,q.1 (↑(s+u:Nat)-↑r) (by omega)]
  simp [localRule,signal,Bool.or_comm]

end Rule30.RingChoice.Line
