import Rule30.QueueDialCutWindow

/-! A one-pass device sees the whole stationary packet stream. It
may have arbitrary initialization, may ignore a finite prefix of
commands, and may report each appointment after any fixed lag. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cut
open Pulse (Word)
open Tint (power)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 600000

structure Device (α : Type) where
  init : α
  next : α → Option Tint.Packet → α
  showBit : α → Bool

variable {α : Type} (D : Device α) (feed : Prism.Feed)

/-- State immediately after consuming this packet, including age zero. -/
def state : Nat → α
  | 0 => D.next D.init (feed 0)
  | s+1 => D.next (state s) (feed (s+1))

theorem causal (s t k : Nat) (h : state D feed s=state D feed t)
    (g : ∀d,0<d → d≤k → feed (s+d)=feed (t+d)) :
    state D feed (s+k)=state D feed (t+k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [←Nat.add_assoc,←Nat.add_assoc,state,state,ih (fun d l a => g d l (by omega)),
      Nat.add_assoc,Nat.add_assoc,g _ (by omega) (by omega)]

variable (p : CTS.Program) (w : Word)

def precise (lag start : Nat) :=
  ∀s,start≤s → (D.showBit (state D (Tint.output p w) (s+lag))=true ↔ entry p w s)

theorem growsPast (k : Nat) : k<delay p w k := by
  have g := Nat.lt_two_pow_self (n:=Tint.rank p w (3*k))
  unfold delay power
  exact Nat.lt_of_le_of_lt (by unfold Tint.rank;omega) g

theorem separate (lag start : Nat) (g : precise D p w lag start)
    (n k l : Nat) (x : Word) (e : flow p w n=false::x)
    (h : k<l) (b : l<n) (u : lag≤k) (r : start≤k) :
    state D (Tint.output p w) (cut p w n k) ≠ state D (Tint.output p w) (cut p w n l) := by
  intro contrary
  have f := growsPast p w k
  have y := causal D (Tint.output p w) _ _ (delay p w k+lag) contrary
    (fun d a z => agreement p w n k l x e h b d a (by omega))
  have m := split p w n k l (by simp [e]) h b
  have a := (g (cut p w n k+delay p w k) (by omega)).mpr m.1
  rw [Nat.add_assoc,y,←Nat.add_assoc] at a
  exact m.2 ((g (cut p w n l+delay p w k) (by omega)).mp a)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cut
