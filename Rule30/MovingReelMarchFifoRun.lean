import Rule30.MovingReelMarchFifoGate

/-!
A stream of gates advances the two-slot queue every 130 ticks.
A gate receives the literal readings observed in the current
round. Its result becomes one input of the next round.
-/
namespace Rule30.MovingReel.March.Fifo
open Drive (Command Program boot)
open Cache (At keep)
open Center.Reverse (word)

abbrev Gates := Nat → Gate
def slot (n : Nat) := 2+5*n
def lane (z : Row) (i : Nat) := run z (26*i) (position i+12)

def stream (f : Gates) (a b : Bool) : Nat → Bool
  | 0 => a
  | 1 => b
  | n+2 => f n (stream f a b n) (stream f a b (n+1))

def cell (f : Gates) (i : Nat) : Command :=
  if i<2 then keep
  else if (i-2)%5=0 then first
  else if (i-2)%5=1 then emit (f ((i-2)/5))
  else keep

def program (f : Gates) : Program := fun i=>some (cell f i)

def Fits (p : Program) (f : Gates) (n : Nat) := ∀i<slot n,p i=some (cell f i)

variable {p : Program} {f : Gates} {z : Row} {n : Nat} {a b : Bool}

theorem Fits.frame (h : Fits p f (n+1)) : Frame p (slot n) (f n) := by
  constructor
  · rw [h _ (by unfold slot;omega),cell,if_neg (by unfold slot;omega),
      if_pos (by unfold slot;omega)]
  · rw [h _ (by unfold slot;omega),cell,if_neg (by unfold slot;omega),
      if_neg (by unfold slot;omega),if_pos (by unfold slot;omega),
      show (slot n+1-2)/5=n by unfold slot;omega]
  all_goals
    rw [h _ (by unfold slot;omega),cell,if_neg (by unfold slot;omega),
      if_neg (by unfold slot;omega),if_neg (by unfold slot;omega)]

theorem Fits.prefix (h : Fits p f (n+1)) : Fits p f n :=
  fun i l=>h i (by unfold slot at *;omega)

theorem runPair (a0 : At p z 0 24 (source a b)) (h : Fits p f n) :
    At p z (slot n) 24 (pair (stream f a b n) (stream f a b (n+1))) := by
  induction n with
  | zero => exact loadPair a0 (h 0 (by decide)) (h 1 (by decide))
  | succ n ih =>
    rw [show slot (n+1)=slot n+5 by unfold slot;omega,stream.eq_3]
    exact (update h.frame (ih h.prefix)).2.2

theorem inputs (a0 : At p z 0 24 (source a b)) (h : Fits p f (n+1)) :
    lane z (slot n+1)=stream f a b n ∧ lane z (slot n+2)=stream f a b (n+1) := by
  have e := update h.frame (runPair a0 h.prefix)
  exact ⟨e.1,e.2.1⟩

theorem feedback (a0 : At p z 0 24 (source a b)) (h : Fits p f (n+2)) :
    lane z (slot (n+1)+1)=lane z (slot n+2) ∧
    lane z (slot (n+1)+2)=f n (lane z (slot n+1)) (lane z (slot n+2)) := by
  have g := inputs a0 h.prefix
  have e := inputs a0 h
  rw [g.1,g.2,e.1,e.2,stream.eq_3]
  exact ⟨rfl,rfl⟩

theorem forever (d : word z 0 24=source a b) (f : Gates) (n : Nat) :
    At (program f) (boot (program f) z) (slot n) 24
      (pair (stream f a b n) (stream f a b (n+1))) :=
  runPair (At.start d _) (fun _ _=>rfl : Fits (program f) f n)

theorem live (d : word z 0 24=source a b) (f : Gates) (n : Nat) :
    let y := boot (program f) z
    lane y (slot (n+1)+1)=lane y (slot n+2) ∧
    lane y (slot (n+1)+2)=f n (lane y (slot n+1)) (lane y (slot n+2)) :=
  feedback (At.start d _) (fun _ _=>rfl : Fits (program f) f (n+2))

end Rule30.MovingReel.March.Fifo
