import Rule30.HiddenTileLiveLimit

namespace Rule30.HiddenTile.Live
open Loop (shift)
def State (s : Program) (j : Int) (e : Bool) (x : Row) :=
  x j=e ∧ ∀ i<j, x i=material s (i-j)

def carry (s : Program) (e : Bool) : Nat → Bool
  | 0 => e
  | n+1 => (s n).action (carry s e n)

variable {s : Program} {j : Int} {e : Bool} {x : Row}

theorem State.ready (p : State s j e x) :
    Ready x j e (s 0) (shift (j-63) (material (next s))) := by
  refine ⟨p.1,?_⟩
  intro i h
  rw [p.2 _ h,layout]

theorem State.advance (p : State s j e x) :
    State (next s) (j-63) ((s 0).action e) (run x 88) :=
  p.ready.next

theorem State.changed (p : State s j e x) (v : Bool) :
    State (next s) (j-63) ((e && v) ^^ (s 0).flip) (run (write x j v) 78) :=
  p.ready.changed v

theorem atZero (s : Program) : atStep s 0=s := by funext i;simp [atStep]
theorem succ (s : Program) (n : Nat) : atStep s (n+1)=next (atStep s n) := by
  funext i
  unfold atStep next
  rw [show n+1+i=n+(i+1) by omega]

theorem State.along (p : State s j e x) (n : Nat) :
    State (atStep s n) (j-63*↑n) (carry s e n) (run x (88*n)) := by
  induction n with
  | zero => simpa [atZero,carry,run]
  | succ n ih =>
    rw [succ,carry,show 88*(n+1)=88*n+88 by omega,run_add,
      show j-63*↑(n+1)=j-63*↑n-63 by omega]
    exact ih.advance

def launch (s : Program) (b : Bool) : Row := fun i =>
  if i<0 then material s i else if i=0 then b else false

theorem initial (s : Program) (b : Bool) : State s 0 b (launch s b) := by
  constructor
  · simp [launch]
  intro i hi
  rw [launch,if_pos hi,Int.sub_zero]

def time (n : Nat) := 88*n
def port (n : Nat) : Int := -63*↑n
def level (n : Nat) : Int := -1-151*↑n

theorem reached (s : Program) (b : Bool) (n : Nat) :
    State (atStep s n) (port n) (carry s b n) (run (launch s b) (time n)) := by
  have h := (initial s b).along n
  rwa [show (0:Int)-63*↑n=port n by unfold port;omega] at h

theorem control (s : Program) (b : Bool) (n : Nat) :
    let x := launch s b
    run x (time n) (port n)=carry s b n ∧
    run x (time n+10) (port n-6)=carry s b n ∧
    run x (time n+10) (port n-5)=(!(carry s b n)) ∧
    run x (time n+10) (port n-4)=(s n).keep := by
  dsimp only
  rw [run_add]
  have p := reached s b n
  have g := p.ready.cells
  rw [atStep,Nat.add_zero] at g
  exact ⟨p.1,g⟩

end Rule30.HiddenTile.Live
