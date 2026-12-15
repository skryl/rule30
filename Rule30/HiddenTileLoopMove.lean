import Rule30.HiddenTileLoopLimit

/-! Each 830-tick transition moves the interface 141 physical
sites west and recovers the next complete command suffix. -/
namespace Rule30.HiddenTile.Loop
open Buffer (Command paint Signal Ready)
open Restart (under)

theorem translate (x : Row) (j b i : Int) (c : Nat → Nat) (d : Nat) :
    under c (j+b) d (shift j x) i=under c b d x (i-j) := by
  unfold under shift
  rw [show j+b-↑d-i-1=b-↑d-(i-j)-1 by omega]
  congr 2
  funext r
  rw [show j+b-↑r-1-j=b-↑r-1 by omega]

theorem translated (x : Row) (j : Int) (r : Bool) :
    Buffer.window j r (shift (j-141) x)=shift j (Buffer.window 0 r (shift (-141) x)) := by
  funext i
  rw [show shift (j-141) x=shift j (shift (-141) x) from by
    funext k; unfold shift;rw [show k-(j-141)=k-j- -141 by omega]]
  change Buffer.window _ _ _ i=Buffer.window _ _ _ (i-j)
  rw [Buffer.window,Buffer.window]
  by_cases l : i<j-189
  · rw [if_pos l,if_pos (by omega),show j-141=j+(0-141) by omega,translate]
  rw [if_neg l,if_neg (by omega),show i-(j-189)=i-j-(0-189) by omega]

theorem layout (s : Program) (j : Int) (i : Int) :
    material s (i-j)=paint j (s 0) (shift (j-141) (material (next s))) i := by
  rw [unfoldRow s,load,paint,paint,translated]
  by_cases l : i<j-906
  · rw [if_pos (by omega),if_pos l,show j-124=j+(0-124) by omega,translate]
  rw [if_neg (by omega),if_neg l,show i-j-(0-906)=i-(j-906) by omega]

def State (s : Program) (j : Int) (e : Bool) (x : Row) :=
  Signal x j e ∧ ∀ i<j, x i=material s (i-j)

def carry (s : Program) (e : Bool) : Nat → Bool
  | 0 => e
  | n+1 => (s n).next (carry s e n)

variable {s : Program} {j : Int} {e : Bool} {x : Row}

theorem State.ready (p : State s j e x) :
    Buffer.Ready x j e (s 0) (shift (j-141) (material (next s))) := by
  refine ⟨p.1,?_⟩
  intro i h
  rw [p.2 _ h,layout]

theorem State.advance (p : State s j e x) :
    State (next s) (j-141) ((s 0).next e) (run x 830) :=
  p.ready.advance

theorem State.clear (p : State s j e x) (l : (s 0).clear=false) :
    State (next s) (j-141) false (run (Buffer.clearAt x j) 48) :=
  p.ready.advanceClear l

theorem atZero (s : Program) : atStep s 0=s := by funext i;simp [atStep]
theorem succ (s : Program) (n : Nat) : atStep s (n+1)=next (atStep s n) := by
  funext i
  unfold atStep next
  rw [show n+1+i=n+(i+1) by omega]

theorem State.along (p : State s j e x) (n : Nat) :
    State (atStep s n) (j-141*↑n) (carry s e n) (run x (830*n)) := by
  induction n with
  | zero => simpa [atZero,carry,run]
  | succ n ih =>
    rw [succ,carry,show 830*(n+1)=830*n+830 by omega,run_add,
      show j-141*↑(n+1)=j-141*↑n-141 by omega]
    exact ih.advance

theorem State.live (p : State s j e x) (n : Nat) :
    run x (830*n+782) (j-141*↑n-119)=(carry s e n || (s n).data) ∧
    run x (830*(n+1)) (j-141*↑(n+1)+5)=carry s e (n+1) := by
  have z := (p.along n).ready.live
  rw [←run_add,←run_add] at z
  rw [show 830*(n+1)=830*n+830 by omega,show j-141*↑(n+1)+5=j-141*↑n-136 by omega,carry]
  exact z

end Rule30.HiddenTile.Loop
