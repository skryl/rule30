import Rule30.DoubleLiveRouteStripes

/-!
A growth-sensitive qualification of the stationary alarm. The first
bead of each ruler pair is a periodic stripe, selected by the mode.
The second is a dyadic veto independent of the mode. The raw operand
is unchanged across modes and across all passes.
-/
namespace Rule30.Two.Scale.Switch
open Double.Live

def gate (mode : Bool) (k r : Nat) :=
  decide (k=0) ^^ decide (r/2%2=1) ^^ (mode && decide (k%2=1))

/-- The odd contacts select halt or reject. At an even contact,
the same stripe instead supplies the phase for the next pass. -/
def stripe (mode : Bool) (k r : Nat) :=
  if r%2=0 then decide (r/2%2=0) else gate mode k r

def pattern (mode : Bool) (m : Nat) : Stripes.Pattern :=
  fun k j => stripe mode k (j/stretch 1 m/2^k)

def ruler (mode : Bool) (m : Nat) := Stripes.ruler 1 (pattern mode m) m
def operand (m n : Nat) := Stripes.operand 1 m n
def Ready (mode : Bool) (m n : Nat) (z : Row) :=
  Fits z (ruler mode m) (operand m n)
def slot (m k j : Nat) := Stripes.slot 1 m k j

variable {mode : Bool} {m n k j : Nat} {b : Train} {z : Row}

theorem ruler_at (mode : Bool) (a : j≤cap 1 m) (l : k≤(cap 1 m).log2) :
    ruler mode m (slot m k j)=stripe mode k (j/stretch 1 m/2^k) ∧
    ruler mode m (slot m k j+1)=(!decide (Val (j/stretch 1 m) k)) :=
  Stripes.ruler_at (pattern mode m) a l

def board (mode : Bool) (m n w : Nat) := Stripes.board 1 (pattern mode m) m n w

def Veto (m : Nat) (b : Train) := Stripes.Veto 1 m b

theorem qualified (a : Fits z b (operand m n)) (v : Veto m b) (h : n≤m) (t : Nat) :
    Halve.alarm.fires (run z t) ↔
      ∃ k, Val n k ∧ b (slot m k (size 1 m n))=true ∧ t=endTick 1 m n k+59 :=
  Stripes.qualified a v h t

theorem Ready.event (a : Ready mode m n z) (h : n≤m) (t : Nat) :
    Halve.alarm.fires (run z t) ↔
      ∃ k, Val n k ∧ gate mode k (n/2^k)=true ∧ t=endTick 1 m n k+59 := by
  rw [qualified a (fun _ _ j k => (ruler_at mode j k).2) h]
  apply exists_congr
  intro k
  by_cases r : Val n k
  · rw [(ruler_at mode (fits 1 h) (Nat.le_trans (r.limit h) (logs 1 m))).1,
      size,Nat.mul_div_cancel_left _ (long _ _),stripe,if_neg (by have := r.2;omega)]
  simp only [r,false_and]

def positive (z : Row) := z (-123) ^^ (z (-57) || !z (-121))

theorem Ready.read (a : Ready mode m n z) (h : n≤m) (u : j≤size 1 m n) (l : k≤m.log2) :
    positive (run z (Halve.tick (cap 1 m) k j))=decide (j<size 1 m n) := by
  exact Stripes.Ready.read (mask:=pattern mode m) a h u l

end Rule30.Two.Scale.Switch
