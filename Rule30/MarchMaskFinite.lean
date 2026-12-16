import Rule30.MarchMaskRound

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

/-! A finite schedule with arbitrary gates and masks.
Only the entry row is prepared. -/
open Toggle (Plan frame)
open Log (Tape)
open Rotor.Front.Pair.Compass.Queue.Flare (bit Base)

abbrev Gates := Nat → Fifo.Gate
def plan (f : Gates) : Plan := fun i=>⟨f i,0⟩

def rail (f : Gates) (x : Tape) (s : Int) (i : Nat) : Nat → Row
  | 0 => fun j=>bit (s+j)
  | k+1 => install (f i) (x i) (rail f x s (i+1) k)

def seed (f : Gates) (x : Tape) (n : Nat) (a b : Bool) : Row := fun j=>
  if j<0 then route [keep,keep] (rail f x (Toggle.phase (plan f) n) 0 n) j
  else Fifo.seed a b j

def value (f : Gates) (x : Tape) (a b : Bool) : Nat → Bool × Bool
  | 0 => (a,b)
  | i+1 =>
    let w := value f x a b i
    let c := f i w.1 w.2
    (!c,w.2 ^^ (c ^^ x i))

variable (f : Gates) (x : Tape) (n : Nat) (a b : Bool) {k : Nat}

theorem recurrence (l : k≤n) :
    Echo.West (frame (seed f x n a b) (plan f) k)
      (rail f x (Toggle.phase (plan f) n) k (n-k)) ∧
    Has (frame (seed f x n a b) (plan f) k) (live (value f x a b k).1 (value f x a b k).2) := by
  induction k with
  | zero =>
    have w : Echo.West (seed f x n a b) (route [keep,keep]
        (rail f x (Toggle.phase (plan f) n) 0 n)) := fun j g=>by rw [seed,if_pos g]
    have e : word (seed f x n a b) 0 24=Fifo.source a b := by
      rw [Center.words_equal (y:=Fifo.seed a b) (b:=0)
        (fun _ _=>by rw [seed,if_neg (by omega)])]
      exact Fifo.initial a b
    exact Duo.start w e
  | succ k ih =>
    have u := ih (by omega)
    rw [show n-k=n-(k+1)+1 by omega,rail] at u
    rw [Toggle.stepFrame,value,show plan f k=⟨f k,0⟩ from rfl]
    exact round u.1 u.2

theorem command (l : k<n) :
    Toggle.arm (plan f) k (seed f x n a b)=
    (f k (value f x a b k).1 (value f x a b k).2 ^^ x k) := by
  have u := recurrence f x n a b (show k≤n by omega)
  rw [show n-k=n-(k+1)+1 by omega,rail] at u
  rw [Toggle.arm,show plan f k=⟨f k,0⟩ from rfl]
  exact (contact u.1 u.2).1

theorem boundary (j : Int) (l : j< -(Toggle.shift (plan f) n:Int)-32*↑(Toggle.elapsed (plan f) n)) :
    seed f x n a b j=bit (252+j) := by
  have w := (recurrence f x n a b (Nat.le_refl n)).1
  rw [Nat.sub_self,rail] at w
  have e : Base (run (seed f x n a b) (Toggle.elapsed (plan f) n)) (-(Toggle.shift (plan f) n:Int)) (Toggle.phase (plan f) n) := by
    intro i g
    have h := w (i- -(Toggle.shift (plan f) n:Int)) (by omega)
    rw [frame,view,show -(Toggle.shift (plan f) n:Int)+(i- -(Toggle.shift (plan f) n:Int))=i by omega] at h
    exact h
  rw [Rotor.Front.Pair.Compass.Queue.Flare.Back.past e j l]
  congr 1;unfold Toggle.phase;omega

theorem east (j : Int) (h : 24≤j) : seed f x n a b j=false := by
  simp [seed,Fifo.seed,show ¬j<0 by omega,show ¬j<24 by omega,
    show j≠11 by omega,show j≠12 by omega]

end Rule30.MovingReel.March.Mask
