import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochRotorOpen

/-!
A literal computed zero flag controls a second stored operand. Three
auxiliary cells depend on the low register alone. The fourth new
cell H is an independent bit. A zero in the recurring low register
toggles H, and every other value leaves it alone.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Gate
open HiddenTile (Strip)
open Ruler (frame)
open LampStop.Octave.Half.Band (Idle Layer)
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

structure Word where
  low : Reg
  high : Bool
  deriving Repr, DecidableEq

def spare (v : Nat) := (0x8266600a >>> (4*v))%16
def Word.seed (w : Word) := 16*w.low.seed+spare w.low.value+w.high.toNat
def Word.value (w : Word) := 8*w.high.toNat+w.low.value
def Word.zero (w : Word) := decide (w.low.value=0)
def Word.next (w : Word) : Word := ⟨w.low.next,w.high ^^ w.zero⟩
def Word.roll (w : Word) (m : Nat) : Word := Nat.rec w (fun _ a => a.next) m
def Word.layer (w : Word) := Layer free 22 w.seed
def Word.clear (w : Word) := (w.layer 148)-2*w.zero.toNat
def Word.tail (w : Word) := Layer (fun t=>free (148+t)) 22 w.clear 124

theorem Word.spec (w : Word) :
    w.seed<2^22 ∧ w.seed.testBit 0=w.high ∧
    w.next.value=(w.value+15)%16 ∧ w.value<16 ∧
    ∀i : Fin 18,w.seed.testBit (4+i.val)=w.low.seed.testBit i.val := by
  rcases w with ⟨⟨_|_,_|_,_|_⟩,_|_⟩ <;> decide

theorem Word.gate (w : Word) :
    (w.layer 15).testBit 2=(!w.zero) ∧
    (w.layer 148).testBit 1=w.zero ∧ w.layer 272=w.next.seed := by
  rcases w with ⟨⟨_|_,_|_,_|_⟩,_|_⟩ <;> decide +kernel

theorem Word.cleared (w : Word) :
    w.clear<2^22 ∧ w.tail.testBit 0=w.high ∧
    ∀i : Fin 22,w.clear.testBit i.val=if i.val=1 then false else (w.layer 148).testBit i.val := by
  rcases w with ⟨⟨_|_,_|_,_|_⟩,_|_⟩ <;> decide +kernel

theorem Word.arithmetic (w : Word) (m : Nat) :
    (w.roll m).value=(w.value+15*m)%16 ∧ (w.roll m).low=w.low.roll m := by
  induction m with
  | zero => exact ⟨(Nat.mod_eq_of_lt w.spec.2.2.2.1).symm,rfl⟩
  | succ m ih =>
    change (w.roll m).next.value=_ ∧ (w.roll m).low.next=_
    rw [(w.roll m).spec.2.2.1,ih.1,ih.2]
    exact ⟨by omega,rfl⟩

def At (x : Row) (j : Int) (w : Word) := Strip x (j-22) 22 w.seed

variable {x : Row} {j : Int} {m k : Nat} {w : Word} {c : Bool}

theorem At.high (h : At x j w) : x (j-22)=w.high := by
  have z := h 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at z
  exact z.trans w.spec.2.1

theorem At.low (h : At x j w) : Strip x (j-18) 18 w.low.seed := by
  intro i l
  rw [show j-18+↑i=j-22+↑(4+i:Nat) by omega,h _ (by omega)]
  exact w.spec.2.2.2.2 ⟨i,l⟩

theorem At.read (h : At x j w) (g : Idle free x j 272) :
    frame x 15 (j-20)=(!w.zero) ∧ frame x 148 (j-21)=w.zero ∧ At (frame x 272) j w.next := by
  have a (n : Nat) (l : n≤272) : Strip (frame x n) (j-22) 22 (w.layer n) :=
    fly h w.spec.1 (fun i b => g i (by omega))
  have p := a 15 (by decide) 2 (by decide)
  have q := a 148 (by decide) 1 (by decide)
  rw [show j-22+↑(2:Nat)=j-20 by omega] at p
  rw [show j-22+↑(1:Nat)=j-21 by omega] at q
  refine ⟨p.trans w.gate.1,q.trans w.gate.2.1,?_⟩
  rw [At,←w.gate.2.2]
  exact a _ (by decide)

theorem At.loop (h : At x j w) (g : Idle free x j (272*k)) (l : m≤k) :
    At (frame x (272*m)) j (w.roll m) := by
  induction m with
  | zero => rw [Nat.mul_zero,Ruler.origin];exact h
  | succ m ih =>
    have a : Idle free (frame x (272*m)) j 272 := by
      intro i u
      obtain ⟨q,y,e⟩ := g (272*m+i) (by omega)
      rw [Ruler.add] at y
      refine ⟨q,y,?_⟩
      rw [e,free,Switch.drive,Switch.drive,if_pos rfl,if_pos rfl,Table.clock,Table.clock,
        show (25+(272*m+i))%68=(25+i)%68 by omega]
    rw [Nat.mul_succ,Ruler.add]
    exact ((ih (by omega)).read a).2.2

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Gate
