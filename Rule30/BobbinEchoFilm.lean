import Rule30.BobbinEchoTemplate

/-! A finite column certificate checks any list of physical observations at arbitrary ticks. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Echo
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (alarm reports pin due point physical)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {w : Word} {i j k m n p r s t d : Nat}

open Queue.Fast.Film (grid)
open Watched.Control.Motion.Vault.Ray (hop_bit)

def Valid (q p : Nat) := q<2^59 ∧ (grid q 59 p).table 59=true

instance (q p : Nat) : Decidable (Valid q p) := by unfold Valid;infer_instance

def sample (q p t j : Nat) := ((grid q 59 p).col (60-j)).testBit (t%2^p)
def Match (q p t z : Nat) := z<2^59 ∧ ∀ j : Fin 59,sample q p t j.val=z.testBit j.val

instance (q p t z : Nat) : Decidable (Match q p t z) := by unfold Match;infer_instance

variable {q v : Nat}

theorem above (h : q<2^59) (t j : Nat) (u : 59≤j) : (walk q t).testBit j=false := by
  induction t generalizing j with
  | zero => exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h
      (Nat.pow_le_pow_right (by decide) u))
  | succ t ih => rw [walk,hop_bit,ih _ u,ih _ (by omega),ih _ (by omega)];rfl

theorem evaluate (h : Valid q p) (t j : Nat) (l : j<59) :
    (walk q t).testBit j=sample q p t j := by
  let e := grid q 59 p
  let z : Row := fun i => q.testBit i.toNat
  have f : Top z 0 q := by intro i;simp [z]
  have g : e.Fits z 59 := by
    constructor
    · intro i l u
      have b : e.col i=0 := by
        rcases show i=0 ∨ i=1 by omega with rfl|rfl <;> rfl
      rw [b,Nat.zero_testBit,show e.top=60 from rfl,
        show (↑(60:Nat):Int)-↑i=0+↑(60-i:Nat) by omega,f.run]
      exact above h.1 _ _ (by omega)
    · intro i u
      change q.testBit (↑(60:Nat)-↑(i+2:Nat):Int).toNat=q.testBit (59-1-i)
      congr 1
      omega
    exact h.2
  have a := g.read t (60-j) (by omega)
  rw [show e.top=60 from rfl,show (↑(60:Nat):Int)-↑(60-j:Nat)=0+↑j by omega,f.run] at a
  exact a

theorem verified (h : Valid q p) (g : Match q p t v) : walk q t=v := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases l : i<59
  · exact (evaluate h _ _ l).trans (g.2 ⟨i,l⟩)
  rw [above h.1 _ _ (by omega),Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le g.1
    (Nat.pow_le_pow_right (by decide) (by omega)))]

end Rule30.ForwardLoom.Bobbin.Fifo.Echo
