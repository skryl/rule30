import Rule30.WatchHeadSieveBlocks

/-! Installation needs just one indexed input bit in addition to
the length. The index is independent of all symbols and all commands. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve.Blocks
open Pulse (Word)

def index : Nat → Nat
  | 0 => 0
  | n+1 => if index n=2*n then 0 else index n+3

theorem literal (n : Nat) (b : Bool) : (tape n b)[index n]?=some b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : index n<(tape n b).length := (List.getElem?_eq_some_iff.mp ih).choose
    rw [length] at h
    rw [tape,earlier,index]
    split
    · rename_i e
      rw [e] at ih
      rw [List.getLastD_eq_getLast?,List.getLast?_eq_getElem?,length,
        show 2*n+1-1=2*n by omega,ih]
      rfl
    rw [List.getElem?_append_right (by change 3≤_;omega),
      show index n+3-(group ((tape n b).getLastD false)).length=index n by
        simp [group],List.getElem?_dropLast,if_pos (by rw [length];omega)]
    exact ih

def read (w : Word) := w[index (w.length/2)]?.getD false

theorem loaded (n : Nat) (b : Bool) : read (tape n b)=b := by
  rw [read,length,show (2*n+1)/2=n by omega,literal]
  rfl

def expand (w : Word) := w.flatMap group

private theorem earlierEnd (w : Word) (v : Bool) :
    earlier (w++[v])=group v++w := by
  simp [earlier,List.getLastD_concat]

private def repeatBack (w : Word) : Nat → Word
  | 0 => w
  | n+1 => earlier (repeatBack w n)

private theorem peel (w u : Word) :
    repeatBack (u++w) w.length=expand w++u := by
  have gen (w u : Word) :
      repeatBack (u++w.reverse) w.length=expand w.reverse++u := by
   induction w generalizing u with
   | nil => simp [repeatBack,expand]
   | cons v w ih =>
    have f (x : Word) (k : Nat) : repeatBack x (k+1)=repeatBack (earlier x) k := by
      induction k with
      | zero => rfl
      | succ k i => rw [repeatBack,i];rfl
    rw [List.length_cons,List.reverse_cons,f,←List.append_assoc,earlierEnd,
      ←List.append_assoc,ih]
    simp [expand]
  simpa using gen w.reverse u

theorem generation (n : Nat) (b : Bool) : tape (3*n+1) b=expand (tape n b) := by
  have e (k : Nat) : tape (n+k) b=repeatBack (tape n b) k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [←Nat.add_assoc,tape,ih];rfl
  rw [show 3*n+1=n+(tape n b).length by rw [length];omega,e]
  simpa using peel (tape n b) []

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve.Blocks
