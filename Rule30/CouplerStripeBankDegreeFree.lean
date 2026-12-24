import Rule30.CouplerStripeBankDegreeCurrent

/-! The live lower word can take all values at any chosen relative time. The inverse of its triangular update is a finite recursion on the number of ranks. -/
namespace Rule30.WriteChain.Bank.Degree
open Carrier (Agree ray)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (slot record)
open Plan.Packed (ones ones_bit)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def initial (t u : Nat) (z : Word) : Nat → Word
  | 0 => fun _ => false
  | n+1 =>
    let w := initial t u z n
    slot w n (z n ^^ Projection.correction t n w u)

theorem recover (t u : Nat) (z : Word) (n : Nat) (i : Nat) (l : i<n) :
    relabel t u (initial t u z n) i=z i := by
  induction n with
  | zero => omega
  | succ n ih =>
    let w := initial t u z n
    let b := z n ^^ Projection.correction t n w u
    have a : Projection.correction t i (slot w n b) u=Projection.correction t i w u :=
      Projection.depends (fun j v => if_pos (by omega))
    change relabel t u (slot w n b) i=z i
    rw [relabel,a,slot]
    by_cases e : i<n
    · rw [if_pos e]
      exact ih e
    rw [if_neg e,show i=n by omega]
    exact (show ∀r q : Bool,((r ^^ q) ^^ q)=r by decide) _ _

def loadedRow (f : Word → Row) (t n : Nat) :=
  ∀w : Word,installed (f w) t n w (w n)

variable {f : Word → Row} {t n : Nat}

theorem live (h : loadedRow f t n) (u : Nat) (z : Word) (i : Nat) (l : i≤n) :
    record (f (initial t u z (n+1))) (t+u) i=z i := by
  let w := initial t u z (n+1)
  have k : ray (f w) t (tap i)=w i := by
    rcases Nat.eq_or_lt_of_le l with rfl|v
    · exact (h w).2.1
    exact lower (h w) i v
  change ray (f w) (t+u) (tap i)=z i
  rw [Projection.simultaneous (h w) l,k]
  exact recover t u z (n+1) i (by omega)

theorem realize (h : loadedRow f t n) (u : Nat) (z : Word) :
    installed (f (initial t u z (n+1))) (t+u) n z (z n) := by
  have g := renewed (h (initial t u z (n+1))) u
  have a := live h u z n (Nat.le_refl _)
  rw [Relay.record] at a
  rw [a] at g
  exact Relay.equivalent g (fun j l => live h u z j (by omega))

end Rule30.WriteChain.Bank.Degree
