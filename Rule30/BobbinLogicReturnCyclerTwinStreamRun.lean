import Rule30.BobbinLogicReturnCyclerTwinStream

/-! The live bank moves on each input bit. Every prefix gets one
checkpoint on the same binary source run. The remaining stack and its
end word are arbitrary. With a blank end word the bank stays live. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends)
set_option Elab.async false

def run (v : Word) : Word → Word
  | [] => v
  | b::w => run (v.flatMap (change b)) w

def start (e : Tape) (v w : Word) := State.mk 0 (bank v++stack e w)
def input (e : Tape) (v w : Word) := Energy.literal 0 (start e v w).ones

theorem runJoin (v w z : Word) : run v (w++z)=run (run v w) z := by
  induction w generalizing v with
  | nil => rfl
  | cons b w ih => exact ih _

theorem actOne {b : Bool} {c t : Tape}
    (h : Sends (phases b) c ((phases b).tail++[0]) t) (v : Word) :
    turns ⟨0,bank v++c⟩ 5=⟨0,bank (v.flatMap (change b))++t⟩ := by
  have d := (update b v).join h
  have a : (phases b).length=5 := by cases b <;> rfl
  have j := Scale.closes (p:=0) (q:=0) (i:=phases b)
    (a:=bank v++c) (by rw [d.1];cases b <;> rfl)
  rw [a,d.2] at j
  exact j

theorem advance (e : Tape) (v : Word) (b : Bool) (w : Word) :
    turns (start e v (b::w)) 5=start e (v.flatMap (change b)) w :=
  actOne (pop e b w) v

theorem process (e : Tape) (v w z : Word) :
    turns (start e v (w++z)) (5*w.length)=start e (run v w) z := by
  induction w generalizing v with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons,show 5*(w.length+1)=5+5*w.length by omega,
      List.cons_append,turns.add,advance,run,ih]

theorem binary (e : Tape) (v w z : Word) :
    let x := input e v (w++z)
    read x (stamp x (5*w.length))=start e (run v w) z := by
  dsimp only
  rw [Fifo.exact,input,Energy.install]
  exact process e v w z

theorem entire (e : Tape) (v w : Word) :
    turns (start e v w) (5*w.length)=⟨0,bank (run v w)++e⟩ := by
  simpa only [List.append_nil] using process e v w []

theorem idle (v : Word) : Sends [0,0] (bank v) [0,0] (bank v) := by
  induction v with
  | nil => exact Sends.empty _
  | cons x v ih =>
    have j : Sends [0,0] [numeral x] [0,0] [numeral x] := by
      apply Reel.sound
      cases x <;> decide +kernel
    exact j.join ih

theorem retained (v w : Word) (n : Nat) :
    let x := input [] v w
    read x (stamp x (5*w.length+2*n))=⟨0,bank (run v w)⟩ := by
  dsimp only
  induction n with
  | zero =>
    simpa only [List.append_nil,Nat.mul_zero,Nat.add_zero,stack,start] using binary [] v w []
  | succ n ih =>
    rw [Fifo.exact] at ih ⊢
    rw [Nat.mul_succ,←Nat.add_assoc,turns.add,ih]
    have j := idle (run v w)
    exact (Scale.closes (p:=0) (q:=0) (i:=[0,0])
      (a:=bank (run v w)) (by rw [j.1];rfl)).trans (by rw [j.2])

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream
