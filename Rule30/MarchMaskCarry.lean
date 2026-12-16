import Rule30.MarchMaskCut

namespace Rule30.MovingReel.March.Mask
open Drive (Command)
open Cache (keep)
open Echo (Segment Has Runs West route field Agree)
open Duo (live)
open Center.Reverse (word)
open ForwardLoom.Braid (view view_run)
set_option maxRecDepth 10000
set_option maxHeartbeats 5600000
set_option Elab.async false

variable {p q z : Row} {a b c d v : Bool} {n i : Nat}
open Toggle (pad model sense result head cmd cargo payload orders sameHead strip operating)

open Log (Split Mark Tape Diff)
open Sand (Difference)
variable {k j : Nat} {x y : Tape}

theorem carry (v : Bool) (s : Split p q k) :
    Split (load v p) (load v q) (k+186) := by
  have a : Split (Toggle.head p false) (Toggle.head q false) (k+195) :=
    s.many (Toggle.orders false)
  have e : Mark (Toggle.pad p) (Toggle.pad q) (k+186) := by
    constructor
    · intro i l
      rw [Toggle.pad,Toggle.pad];exact a.1 _ (by omega) (by omega)
    rw [Toggle.pad,Toggle.pad,show (-10:Int)-↑(k+186:Nat)= -1-↑(k+195:Nat) by omega]
    exact a.2
  exact (e.carry _ _).wrap

theorem step (v : Bool) (s : Split p q k) (g : Fifo.Gate) :
    Split (install g v p) (install g v q) (k+1091) := by
  have h := ((carry v s).many (stage v)).many (Duo.gate fun x _=>x)
  exact (((h.many Duo.take).duo.many Duo.put).many (Duo.gate g))

theorem past (f : Gates) (s : Int) (i : Nat)
    (e : (∀j<k,x (i+j)=y (i+j)) ∧ x (i+k)≠y (i+k)) (l : k<n) :
    Split (rail f x s i n) (rail f y s i n) (1091*k+896) := by
  induction k generalizing i n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [rail,rail]
      exact first e.2 _ _ _
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have r := ih (n:=n) (i+1) (by
        constructor
        · intro j h
          rw [show i+1+j=i+(j+1) by omega]
          exact e.1 _ (by omega)
        rw [show i+1+k=i+(k+1) by omega]
        exact e.2) (by omega)
      have a : x i=y i := e.1 0 (by omega)
      rw [rail,rail,←a,show 1091*(k+1)+896=1091*k+896+1091 by omega]
      exact step (x i) r (f i)

def pos (k : Nat) : Int := -975-1091*↑k

theorem launch (f : Gates) (a b : Bool) (w : Diff x y k) (l : k<n) :
    Difference (seed f x n a b) (seed f y n a b) (pos k) := by
  have e : Split _ _ (1091*k+896+78) :=
    (past (x:=x) (y:=y) f (Toggle.phase (plan f) n) 0
      (by simpa [Diff] using w) l).many [Cache.keep,Cache.keep]
  unfold pos
  constructor
  · rw [seed,seed,if_pos (by omega),if_pos (by omega),
      show -975-1091*(k:Int)= -1-↑(1091*k+896+78:Nat) by omega]
    exact e.2
  intro j g
  rw [seed,seed]
  split
  · exact e.1 _ (by omega) (by omega)
  rfl

end Rule30.MovingReel.March.Mask
